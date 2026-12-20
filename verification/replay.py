"""Inspect a Lean 4.36 export and ask Lean's own kernel to check it.

Python 3.10+, standard library only. The kernel validates declarations, whereas
this script checks the requested names, two goal aliases, axioms and metadata.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

PIN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
NS = "GoldbachReview."
FULL = ("improved_distribution", "intervals_iff", "manuscript_iff",
        "manuscript_one", "exceptional_rows", "base_distribution",
        "single_main", "single_exceptional")
ALIASES = {NS + "improved_distribution": NS + "ImprovedGoal",
           NS + "base_distribution": NS + "BaseGoal"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def need(test, message):
    if not test:
        raise ValueError(message)


def inspect(path, compact=False, expected=None):
    targets = [NS + t for t in (FULL[:1] if compact else FULL)]
    parts = {part for n in (*targets, *ALIASES.values(), *AXIOMS) for part in n.split(".")}
    idx, expr, found = {0: ""}, {}, {}
    axioms = []
    h = hashlib.sha256()
    count = 0
    with path.open("rb") as stream:
        head = stream.readline()
        h.update(head)
        meta = json.loads(head)["meta"]
        need(meta["lean"]["githash"] == PIN and meta["lean"]["version"] == "4.36.0",
             "Wrong Lean version in export")
        for line in stream:
            h.update(line)
            if line.startswith(b'{"in":'):
                r = json.loads(line)
                s = r.get("str")
                if s and s["str"] in parts and s["pre"] in idx:
                    idx[r["in"]] = (idx[s["pre"]] + "." + s["str"]).lstrip(".")
            elif line.startswith(b'{"axiom":'):
                axioms.append(idx.get(json.loads(line)["axiom"]["name"], "?"))
            elif line.startswith(b'{"const":') and b'"us":[]' in line:
                r = json.loads(line)
                name = idx.get(r["const"]["name"])
                if name in ALIASES.values():
                    expr[r["ie"]] = name
            elif line.startswith(b'{"thm":'):
                count += 1
                thm = json.loads(line)["thm"]
                name = idx.get(thm["name"])
                if name in targets:
                    need(name not in found, f"Repeated target {name}")
                    found[name] = expr.get(thm["type"])
    actual = h.hexdigest()
    if expected:
        need(actual == expected.lower(), "Export checksum mismatch")
    need(set(found) == set(targets), f"Missing targets: {set(targets) - set(found)}")
    need(sorted(axioms) == sorted(AXIOMS), f"Unexpected axioms: {axioms}")
    for name in targets:
        if name in ALIASES:
            need(found[name] == ALIASES[name], f"Unexpected goal for {name}")
        print("FOUND", name, found[name] or "(see type in source)")
    print("AXIOMS", *sorted(axioms))
    print(f"THEOREMS {count} including dependencies")
    print("SHA256", actual, flush=True)
    return actual


def kernel(path, paranoid=False):
    env = os.environ.copy()
    for k in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(k, None)
    lean = shutil.which("lean")
    need(lean, "Install the pinned Lean toolchain")
    ver = subprocess.check_output([lean, "--version"], env=env, text=True)
    need(PIN in ver, f"Expected Lean 4.36.0 at {PIN}, got {ver}")
    # Use the selected toolchain itself, even if the launcher is an elan shim.
    prefix = Path(subprocess.check_output([lean, "--print-prefix"], env=env, text=True).strip())
    for tool in (["leanchecker", "leanchecker-paranoid"] if paranoid else ["leanchecker"]):
        exe = prefix / "bin" / (tool + (".exe" if os.name == "nt" else ""))
        print("Running", tool, "--from-export", path.name, flush=True)
        subprocess.run([exe, "--from-export", path.resolve()], check=True, env=env)
        print("PASS", tool, flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("path", type=Path, nargs="?", default=Path("distribution.jsonl"))
    ap.add_argument("--compact", action="store_true", help="Expect the reading edition only")
    ap.add_argument("--paranoid", action="store_true", help="Also run leanchecker-paranoid")
    ap.add_argument("--sha256", help="Expected SHA-256 of the uncompressed export")
    args = ap.parse_args()
    checksum = args.sha256
    if not checksum:
        sidecar = args.path.with_suffix(".sha256")
        if sidecar.exists():
            checksum = sidecar.read_text(encoding="ascii").split()[0]
        else:
            print("No reference checksum. Checking a local export.", file=sys.stderr)
    inspect(args.path, args.compact, checksum)
    kernel(args.path, args.paranoid)


if __name__ == "__main__":
    main()
