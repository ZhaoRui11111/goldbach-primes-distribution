"""Check a source inventory, create a portable source zip, or assemble a replay kit."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import os
import subprocess
import zipfile

from replay import FULL

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "SHA256SUMS"
TOP = {"LICENSE", ".gitattributes", ".gitignore", "CITATION.bib", "CITATION.cff", "RIGHTS.md",
       "README.md", "README.zh-CN.md"}
PATTERNS = (".github/workflows/*.yml", ".github/ISSUE_TEMPLATE/*.md", "docs/*.md",
            "docs/.nojekyll", "docs/index.html", "lean/Expanded.lean", "lean/lean-toolchain",
            "lean/lake-manifest.json", "lean/lakefile.toml", "lean/Goldbach/*.lean",
            "lean/Reading/*.lean", "lean/Reading/names.txt", "paper/main.pdf",
            "paper/main.tex", "paper/LICENSE.md", "third-party/*.txt", "third-party/README.md",
            "verification/*.py", "verification/check_reader.cjs", "verification/*.md", "verification/*.sh",
            "verification/*.txt", "verification/reader.html", "verification/theorem-map.md.in")


def digest(file):
    h = sha256()
    with file.open("rb") as f:
        for part in iter(lambda: f.read(1 << 20), b""):
            h.update(part)
    return h.hexdigest()


def inventory():
    paths = {ROOT / name for name in TOP}
    for pattern in PATTERNS:
        paths.update(ROOT.glob(pattern))
    pairs = {}
    for path in sorted(paths):
        name = path.relative_to(ROOT).as_posix()
        if path.resolve() != path or not path.is_file() or path.stat().st_size > 10 * 1024**2:
            raise ValueError(f"Unexpected project input: {name}")
        pairs[name] = path
    for name, file in pairs.items():
        if file.suffix == ".md":
            for url in re.findall(r"\]\(([^)]+)\)", file.read_text(encoding="utf-8")):
                if url.startswith(("https://", "#")):
                    continue
                target, _, fragment = url.partition("#")
                dest = (file.parent / target).resolve()
                relative = dest.relative_to(ROOT).as_posix()
                if relative not in pairs and relative != INDEX.name:
                    raise ValueError(f"Broken link in {name}: {url}")
                if re.fullmatch("L[0-9]+", fragment):
                    if int(fragment[1:]) > len(dest.read_text(encoding="utf-8").splitlines()):
                        raise ValueError(f"Invalid line in {name}: {url}")
    return pairs


def check_files(entries, git_index=False):
    """Check the whole distribution, including files outside our packaging patterns."""
    expected = set(entries) | {INDEX.name}
    if (ROOT / ".git").exists():
        def listed(*args):
            raw = subprocess.check_output(["git", "ls-files", "-z", *args], cwd=ROOT)
            return {n.decode("utf-8") for n in raw.split(b"\0") if n}
        tracked = listed("--cached")
        others = listed("--others", "--exclude-standard")
        actual = tracked | others
        if git_index:
            if others:
                raise ValueError(f"Untracked files in review tree: {sorted(others)}")
            subprocess.run(["git", "diff", "--quiet", "--"], cwd=ROOT, check=True)
            actual = tracked
    else:
        if git_index:
            raise ValueError("--git requires a Git checkout")
        actual = set()
        for folder, dirs, files in os.walk(ROOT):
            parent = Path(folder).relative_to(ROOT)
            for name in dirs[:]:
                path = parent / name
                if path.as_posix() in {"lean/.lake", "dist"} or name == "__pycache__":
                    dirs.remove(name)
                elif (ROOT / path).is_symlink():
                    raise ValueError(f"Unexpected link: {path}")
            for filename in files:
                actual.add((parent / filename).as_posix())
    if actual != expected:
        raise ValueError(f"Unlisted files: {sorted(actual - expected)}. "
                         f"Missing files: {sorted(expected - actual)}")
    print("MATCH", len(expected), "files in", "Git index" if git_index else "distribution")


def sums(entries):
    return "".join(digest(entries[n]) + "  " + n + "\n" for n in sorted(entries)).encode("utf-8")


def archive(dest, items, prefix="", extra=None):
    dest.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(dest, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as z:
        for name in sorted(items.keys() | (extra or {}).keys()):
            info = zipfile.ZipInfo(prefix + name, (2026, 12, 20, 0, 0, 0))
            info.create_system = 3
            info.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            with z.open(info, "w") as sink:
                if name in items:
                    with items[name].open("rb") as src:
                        for block in iter(lambda: src.read(1 << 20), b""):
                            sink.write(block)
                else:
                    sink.write(extra[name])
    with zipfile.ZipFile(dest) as z:
        for name, file in items.items():
            h = sha256()
            with z.open(prefix + name) as src:
                for block in iter(lambda: src.read(1 << 20), b""):
                    h.update(block)
            if h.hexdigest() != digest(file):
                raise ValueError("Archive mismatch: " + name)
        for name, data in (extra or {}).items():
            if z.read(prefix + name) != data:
                raise ValueError("Archive mismatch: " + name)
    print("ARCHIVE", dest.name, dest.stat().st_size, digest(dest))


def kit(path, dest):
    if path.name not in ("distribution.jsonl", "reading.jsonl"):
        raise ValueError("Expected an export produced by verification/verify.py")
    if digest(path) != path.with_suffix(".sha256").read_text(encoding="ascii").split()[0]:
        raise ValueError("Export checksum mismatch")
    reading = path.name == "reading.jsonl"
    items = {path.name: path, path.stem + ".sha256": path.with_suffix(".sha256"),
             "replay.py": ROOT / "verification/replay.py",
             "lean-toolchain": ROOT / "lean/lean-toolchain", "RIGHTS.md": ROOT / "RIGHTS.md",
             "LICENSE": ROOT / "LICENSE",
             "lean/lake-manifest.json": ROOT / "lean/lake-manifest.json",
             "TARGETS.md": ROOT / "verification/TARGETS.md"}
    for f in (ROOT / "third-party").glob("*"):
        if f.is_file() and (f.name == "README.md" or f.suffix == ".txt"):
            items["third-party/" + f.name] = f
    targets = ", ".join(FULL[:1] if reading else FULL)
    cmd = "python3 replay.py " + path.name + (" --compact" if reading else "") + " --paranoid"
    readme = f"""# Goldbach primes in arithmetic progressions

Rui Zhao, Independent Researcher. Preprint, revision 5 (1.0.0-rc.3).
The original code is licensed under Apache 2.0. See LICENSE and RIGHTS.md.

This archive contains the {'reading' if reading else 'full'} Lean export.
Targets in the GoldbachReview namespace are {targets}.
See TARGETS.md for their statements and for the distinction between the two exports.

Extract all files. With Python 3.10+ and Lean 4.36.0 installed, run from this folder

    {cmd}

On Windows replace python3 with python. Successful checks exit with status zero.
The inspector checks the file fingerprint, metadata, named targets and axiom list.
The Lean tools check the proof. Both tools belong to the same Lean distribution.
No Mathlib checkout or original working directory is needed. For the raw kernel command run

    leanchecker --from-export {path.name}

Compare the archive checksum to a separately supplied record. A checksum inside an archive alone
does not establish provenance. See RIGHTS.md for attribution. This result permits exceptions and
does not prove the binary Goldbach conjecture. See the companion source for statement checks.
"""
    instructions = readme.encode("utf-8")
    checksums = sums(items) + f"{sha256(instructions).hexdigest()}  README.md\n".encode("ascii")
    archive(dest, items, extra={"README.md": instructions, "SHA256SUMS": checksums})


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="Update the source inventory")
    mode.add_argument("--check", action="store_true", help="Check the source inventory")
    mode.add_argument("--source", type=Path, metavar="ZIP")
    mode.add_argument("--kit", type=Path, nargs=2, metavar=("EXPORT", "ZIP"))
    ap.add_argument("--git", action="store_true", help="Also require a matching, fully staged Git index")
    args = ap.parse_args()
    if args.git and not args.check:
        ap.error("--git requires --check")
    if args.kit:
        kit(*args.kit)
        return
    entries = inventory()
    data = sums(entries)
    if args.write:
        INDEX.write_bytes(data)
        print("WROTE", len(entries), "file fingerprints")
        return
    if INDEX.read_bytes() != data:
        raise ValueError("Snapshot mismatch. Compare the checked files with SHA256SUMS.")
    check_files(entries, args.git)
    print("MATCH", len(entries), "source fingerprints")
    if args.source:
        entries[INDEX.name] = INDEX
        archive(args.source, entries, prefix="goldbach-primes-distribution/")


if __name__ == "__main__":
    main()
