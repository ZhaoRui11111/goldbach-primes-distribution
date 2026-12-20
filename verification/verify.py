"""Build and audit both editions. Optionally export and replay the proof."""
import argparse
import hashlib
import json
from pathlib import Path
import os
import re
import subprocess
import sys
from replay import FULL, NS, PIN, inspect, kernel, need

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
UPSTREAM = "680ebf45ebb457afe32867228463c8252986ad54"
MANIFEST = "8b1e1c2c1a6bedf883cb255fecb6680b2058997997190ed0f783d71f4a587a2c"
HASHES = {
    "SingleInterval": "13236c81f4c710d384fcb140c084fc0123738d51a2c2bd1710d75518c8a6527e",
    "Target": "1a58d575d019934a654d83c503a40d1fa98a6438729344984135f694205819aa",
    "Singular": "4ba4cfbc497dbaa3a840eea90d606962a61392d1400bc3af6088a50c6b645e53",
}


def run(*cmd, **kwargs):
    print("+", *map(str, cmd), flush=True)
    return subprocess.run(cmd, cwd=LEAN, check=True, **kwargs)


def version(*cmd):
    return subprocess.check_output(cmd, cwd=LEAN, text=True).strip()


def inputs():
    files = [LEAN / name for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml",
                                       "Reading/names.txt", "Expanded.lean")]
    for folder in ("Goldbach", "Reading"):
        files.extend(sorted((LEAN / folder).glob("*.lean")))
    return {f.relative_to(LEAN).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest() for f in files}


def audit_inputs():
    stamp = inputs()
    for key, expected in HASHES.items():
        need(stamp["Goldbach/" + key + ".lean"] == expected, f"{key} changed")
    for folder, count, size in [("Goldbach", 1376, 337), ("Reading", 1291, 30)]:
        files = sorted((LEAN / folder).glob("*.lean"))
        need(len(files) == size, "Unexpected file count in " + folder)
        names = []
        for f in files:
            s = f.read_text(encoding="utf-8")
            names.extend(NS + name for name in re.findall(r"^(?:lemma|theorem)\s+([^\s({]+)", s, re.M))
            need(not re.search(r"(?m)^(?:axiom|unsafe|opaque)\s|\b(sorry|admit|native_decide)\b", s),
                 "Check proof source " + f.name)
        need(count == len(names) == len(set(names)), "Unexpected theorem list in " + folder)
        if folder == "Reading":
            listed = (LEAN / "Reading/names.txt").read_text(encoding="utf-8").splitlines()
            need(sorted(listed) == sorted(names), "Reading audit does not match source")
        else:
            audit = (LEAN / "Goldbach/Audit.lean").read_text(encoding="utf-8")
            listed = set(re.findall(r"GoldbachReview\.[^,\]\s]+(?=[,\]])", audit))
            need(not (set(names) - listed), "Incomplete full audit")
        print(f"{folder}: inventory of {count} distinct named theorems and lemmas")
    need((LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0", "Toolchain changed")
    need(stamp["lake-manifest.json"] == MANIFEST, "Dependency manifest differs from the reviewed snapshot")
    packages = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    pins = {d["name"]: d["rev"] for d in packages}
    need(len(pins) == len(packages) == 10 and pins["conjectures"] == UPSTREAM
         and pins["mathlib"] == MATHLIB and all(re.fullmatch("[0-9a-f]{40}", rev) for rev in pins.values()),
         "Unexpected dependency lock")
    return stamp, pins


def check_deps(pins):
    for name, rev in pins.items():
        path = LEAN / ".lake/packages" / name
        need(version("git", "-C", str(path), "rev-parse", "HEAD") == rev, "Revision mismatch: " + name)
        run("git", "-C", str(path), "diff", "--quiet", "HEAD", "--")
    print("Confirmed all ten locked checkouts", flush=True)


def check_signatures():
    """Ask Lean to compare the eight printed signatures with the imported declarations."""
    text = (ROOT / "verification/TARGETS.md").read_text(encoding="utf-8")
    checks = ["import Audit", "open GoldbachReview Finset Filter Real MeasureTheory",
              "open scoped Classical", "set_option autoImplicit false"]
    names = []
    for code in re.findall(r"^```lean\n(.*?)^```$", text, re.M | re.S):
        for block in code.strip().split("\n\n"):
            if not block.startswith("theorem "):
                continue
            # Each signature has either no binders or a last parenthesised premise.
            match = re.fullmatch(r"theorem (\w+)(\s+.*?\))? :\s+(.+)", block, re.S)
            need(match, f"Cannot read target signature: {block}")
            name, binders, conclusion = match.groups()
            names.append(name)
            # Proof arguments in these signatures are nondependent. In a forall
            # type the premise names are unused, unlike in a theorem body.
            premises = re.sub(r"\(\w+ : ", "(_ : ", binders or "")
            goal = ("∀" + premises + ", " if premises else "") + conclusion
            checks.append(f"example : {goal} := @{NS}{name}")
    need(sorted(names) == sorted(FULL), "The target guide and export list differ")
    run("lake", "env", "lean", "-DwarningAsError=true", "--stdin",
        input=("\n\n".join(checks) + "\n").encode("utf-8"))
    print(f"MATCH: {len(names)} printed theorem signatures", flush=True)


def export(directory, reading, paranoid):
    directory.mkdir(parents=True, exist_ok=True)
    out = directory / ("reading.jsonl" if reading else "distribution.jsonl")
    module = "G29Distribution" if reading else "Audit"
    targets = FULL[:1] if reading else FULL
    tmp = out.with_suffix(".partial")
    with tmp.open("wb") as stream:
        run("lake", "env", "leanexport", module, "--", *[NS + t for t in targets], stdout=stream)
    digest = inspect(tmp, reading)
    kernel(tmp, paranoid)
    tmp.replace(out)
    out.with_suffix(".sha256").write_bytes(f"{digest}  {out.name}\n".encode("ascii"))
    print("Verified", out.name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, metavar="DIRECTORY",
                        help="Write both exports and run Lean's kernel on each")
    parser.add_argument("--export-edition", choices=["full", "reading", "both"], default="both",
                        help="Limit export and replay to one edition. The source checks still cover both.")
    parser.add_argument("--paranoid", action="store_true", help="Also run leanchecker-paranoid")
    parser.add_argument("--inventory", action="store_true", help="Only inspect sources and locks")
    parser.add_argument("--graphs", action="store_true", help="Regenerate both dependency tables")
    args = parser.parse_args()
    if args.inventory and (args.export or args.graphs or args.paranoid):
        parser.error("Inventory mode cannot build or check exports")
    if args.export_edition != "both" and not args.export:
        parser.error("--export-edition requires --export")
    if args.paranoid and not args.export:
        parser.error("--paranoid requires --export")
    os.environ.pop("LEAN_PATH", None)
    os.environ.pop("LEAN_SRC_PATH", None)
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    initial, pins = audit_inputs()
    if args.inventory:
        return
    out = args.export.resolve() if args.export else None
    os.chdir(LEAN)
    tool = version("lean", "--version")
    print(tool, flush=True)
    need(PIN in tool, "Unexpected Lean binary")
    run("lake", "build")
    check_deps(pins)
    run("lake", "env", "lean", "-DwarningAsError=true", "Expanded.lean")
    check_signatures()
    if args.graphs:
        for f in ("Goldbach/Dependencies.lean", "Reading/Check.lean"):
            run("lake", "env", "lean", "-DwarningAsError=true", f)
        run(sys.executable, "-B", "../verification/navigation.py", "--check")
    run(sys.executable, "-B", "../verification/check_review.py")
    if out:
        editions = {"full": (False,), "reading": (True,), "both": (False, True)}
        for reading in editions[args.export_edition]:
            export(out, reading, args.paranoid)
    need(inputs() == initial, "Inputs changed during verification")
    print("PASS: source checks complete", flush=True)


if __name__ == "__main__":
    main()
