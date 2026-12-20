# Verification

[Recorded results](RESULTS.md) · [Target signatures](TARGETS.md) · [Equation index](../docs/theorem-map.md) · [Project](../README.md)

## 1. Check an exported proof

The full and reading replay kits accompany Rui Zhao’s preprint (revision 5, Lean project 1.0.0-rc.3). Both kits include the software licence and third-party notices. The full kit requests eight declarations, including Theorem 1 and Corollary 1 in the one-interval form used on page 1. The reading kit requests only the two-interval theorem `improved_distribution`. Each kit contains one uncompressed Lean export after extraction, its SHA-256, a copy of `replay.py`, the toolchain selection and instructions. Use Python 3.10 or newer and Lean 4.36.0. The checker reads the export without Mathlib, Lake packages or a compiled project. It requires an installed toolchain, including `leanchecker`. The option below also runs `leanchecker-paranoid` from that toolchain.

After checking the outer archive against the supplied checksums, extract the desired kit and run the corresponding command **inside its directory**.

```sh
# Full edition
python3 replay.py distribution.jsonl --paranoid

# Reading edition, in its own directory
python3 replay.py reading.jsonl --compact --paranoid
```

On Windows use `python` or `py -3` in place of `python3`. If using elan, run inside the directory with the supplied `lean-toolchain`. For an already installed toolchain the kernel commands can also be run directly.

```sh
leanchecker --from-export distribution.jsonl
leanchecker-paranoid --from-export distribution.jsonl
```

Look for exit status zero and a successful kernel message from each program. The two programs come from the same Lean release. The Python script inspects names, toolchain identity, axiom declarations, the two named goal aliases where applicable, and the checksum when available. Kernel checking is a separate step. The companion checksum detects differences from a given file. To establish provenance, compare it to a separately obtained fingerprint.

## 2. Rebuild from source

Prerequisites are Git, elan with Lean 4.36.0, and Python 3.10 or newer. The build and replay scripts use only the Python standard library. The optional PDF check in Section 4 uses pypdf with optional fontTools support for font decoding. The first build needs access to the pinned sources or equivalent local copies. A short checkout path is helpful on Windows. Keep `lean/lake-manifest.json` and `lean/lean-toolchain` unchanged.

Start in the project root. The commands below check the snapshot, fetch the optional Mathlib cache, build both targets and run the source checks.

```sh
python3 verification/snapshot.py --check
cd lean
lake exe cache get
cd ..
python3 verification/verify.py --graphs
```

The Mathlib cache is optional. Without it, Lake may need to compile Mathlib from source. Do not run `lake update` to reproduce this snapshot. The ten Git dependencies are recorded in [the lockfile](../lean/lake-manifest.json). On a smaller machine set `LEAN_NUM_THREADS` before starting the build. The Python runner defaults to 3 when it is unset.

For a clean run, extract the source snapshot into a new directory. The proof modules are uncompiled in the archive. The command below runs the source and graph checks, writes both JSONL exports and replays each through the two checkers. Allow several GiB for temporary files in addition to the Lean toolchain and dependency trees.

```sh
python3 verification/verify.py --graphs --export dist --paranoid
```

To restrict export and replay to one edition, add `--export-edition full` or `--export-edition reading`. Both editions are still built and audited.

The POSIX wrapper accepts the same flags, for example `sh verification/verify.sh --inventory`. On Windows use Python directly. Each failed build, changed input, unexpected target or axiom, graph mismatch, or failed replay is a nonzero exit. The two exports are written under separate names. Kernel replay is CPU and memory intensive.

## 3. Inspect a single part

From `lean/`, `lake build FullProof` builds the full modules and their audit. In a new file under `lean/`, use `import Audit` for the full edition and `import G29Distribution` for the reading edition. `lake build ReadingProof` builds the 29 chapters and their audit. Both editions use the namespace `GoldbachReview`. Their module names are distinct and their audits run separately. Do not import both editions into one Lean file.

- [Full audit](../lean/Goldbach/Audit.lean) checks the transitive axiom sets for 1,376 theorems and lemmas. The proof inventory is checked against the list in that file.
- [Reading audit](../lean/Reading/Check.lean) checks the expanded statement and the 1,291 names in [names.txt](../lean/Reading/names.txt). The graph counts only dependencies internal to this project.
- [Expanded.lean](../lean/Expanded.lean) checks the full statement, the single-interval least upper bound, and the mean square and corollary in both formulations. It also prints the eight target types. The verification runner separately asks Lean to match each signature in [TARGETS.md](TARGETS.md) against its declaration in the compiled full edition. Run `lake env lean -DwarningAsError=true Expanded.lean` after building the full edition.
- `python3 verification/verify.py --inventory` checks the counts, the fingerprints of `Target`, `Singular` and `SingleInterval`, the toolchain and the complete dependency manifest without invoking Lean. A build also compares the ten checked-out Git revisions and checks for changes to tracked dependency files.
- `python3 verification/check_review.py` runs exact finite checks for the arithmetic coefficient, rational spacing and exponent arithmetic. They provide regression tests only.
- `python3 verification/snapshot.py --check` checks file contents and detects files outside the inventory. In a Git checkout, ignored files are excluded. Add `--git` to require a matching index, no untracked files outside the ignore rules, and no unstaged changes. In an extracted distribution the check skips `lean/.lake`, `dist` and Python bytecode cache directories. Run it before generating extra files.
- `python3 verification/navigation.py --check` compares the reader and equation map to the two generated dependency tables. Regenerate the tables with `--graphs` on the main verification command. After intentional changes, omit `--check` on `navigation.py` to write updated files.

Lake may report notices about legacy imports in files that use Mathlib and warnings from upstream libraries. The project sets Lean's `-DwarningAsError=true` for both proof targets. Look for the two audit messages, the checks on both generated documents and the final `PASS: source checks complete`.

## 4. Rebuild the paper

From `paper/`, run `tectonic --untrusted --keep-logs main.tex`. Add `-C` when all TeX packages are cached. The bibliography is embedded in the source. Generated timestamps can change a PDF checksum. Check the original snapshot before rebuilding it, or build the paper in a temporary directory.

For the optional local PDF check install `pypdf` and `fonttools`, then run `python3 verification/check_paper.py` from the project root. The check reads page destinations from the PDF, matches the numbered equations to the index, verifies internal links and checks the byline, licence link and embedded fonts. Pass a different PDF as the first argument to inspect a rebuild. A separate visual comparison is still useful.

An optional browser regression test is provided in [check_reader.cjs](check_reader.cjs). With Node.js, Playwright and its Chromium browser available, run `node verification/check_reader.cjs` from the project root. Set `PLAYWRIGHT_CHANNEL=msedge` to use an installed Edge browser instead. The test uses an offline context, walks all 24 equations in both languages and editions at two screen widths, and checks the shared link between (17) and (19). It also accepts the path to a standalone reader as the first argument.

## 5. Prepare a local snapshot

After intentional changes, regenerate the reader and index, then run `python3 verification/snapshot.py --write` and review the diff. The digest file is part of the source archive. It excludes its own digest. From a reviewed checkout the following commands produce separate local archives under `dist`. Generate the exports with the command in Section 2 first.

```sh
python3 verification/snapshot.py --source dist/source.zip
python3 verification/snapshot.py --kit dist/distribution.jsonl dist/full-kernel.zip
python3 verification/snapshot.py --kit dist/reading.jsonl dist/reading-kernel.zip
```

The [read-only workflow](../.github/workflows/verify.yml) checks the Git inventory and rebuilds the proofs and equation index. A manual run also exports and replays both editions with both Lean checkers. To repeat the check on the exact source of [v1.0.0-rc.3](https://github.com/ZhaoRui11111/goldbach-primes-distribution/releases/tag/v1.0.0-rc.3), open the workflow on `main` and select **Verify the exact v1.0.0-rc.3 source commit**. This uses the workflow from `main` and checks out the frozen commit `ae22b888e7a6a6426b31538f6bcdd1b209a8788f`. On GitHub-hosted Ubuntu runners the workflow frees space occupied by unused SDKs before downloading Mathlib. TeX compilation and PDF inspection are local checks. The workflow has no publication step.
