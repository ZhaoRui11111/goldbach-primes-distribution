# Verification record

**Rui Zhao · Revision 5 · 1.0.0-rc.3 · 20–21 December 2026**

The full edition contains the [one-interval statements](../lean/Goldbach/SingleInterval.lean) of Theorem 1 and Corollary 1. Both follow from the same analytic argument as the two-interval theorem. The equality of the two discrepancies uses the least upper bound over genuine intervals and the actual count of admissible residues.

## Build and statement checks

| Check | Result |
|---|---|
| Toolchain | Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Windows x86-64 |
| Dependencies | Manifest fingerprint matched. All ten checked-out revisions matched the [lockfile](../lean/lake-manifest.json), with no tracked changes. |
| Full edition | 335 mathematics modules, an axiom audit and a dependency collector. All 1,376 explicit theorems and lemmas passed the audit. |
| Reading edition | 29 chapters and a separate audit. All 1,291 explicit theorems and lemmas passed. |
| Statements | [Expanded.lean](../lean/Expanded.lean) compiled. Lean matched the eight signatures in [TARGETS.md](TARGETS.md) against the compiled full edition. |
| Navigation | Fresh dependency tables matched the [reader](../docs/index.html) and [equation index](../docs/theorem-map.md). Each reading route was checked against both main proofs. |
| Finite checks | 16,000 rational identities, 77,284 ordered pairs of reduced fractions, and the exponent calculations passed. |

The Lean source files are unchanged from the preceding review copy. We ran `lake build`, rechecked the expanded statements and generated fresh exports for both editions using the pinned local dependency trees and existing build caches. The build used no network fetches. Lake reported module-system notices and warnings from upstream libraries. Both project targets set `-DwarningAsError=true` for Lean diagnostics. This describes the local Windows run recorded in the tagged source archive.

## Independent Ubuntu build

On 21 December 2026 (UTC+8), [GitHub Actions run 50649161454](https://github.com/ZhaoRui11111/goldbach-primes-distribution/actions/runs/50649161454) checked out the [frozen release commit](https://github.com/ZhaoRui11111/goldbach-primes-distribution/commit/ae22b888e7a6a6426b31538f6bcdd1b209a8788f) on a fresh Ubuntu 24.04 x86-64 runner. The first attempt had exhausted the runner's disk during setup. The [updated workflow](../.github/workflows/verify.yml) freed space occupied by unused SDKs before fetching the locked dependencies and the Mathlib cache. The release tag did not move.

Both editions built with Lean 4.36.0. The ten dependency revisions, eight printed signatures, axiom audits, dependency graphs and finite checks passed. Both exports passed both kernel checks. Their SHA-256 digests matched the Windows values below. The tracked source inventory matched before and after the run. The PDF and browser checks were performed locally.

The dependency chain of `improved_distribution` contains 1,294 explicit theorems and lemmas in the full edition and 1,290 in the reading edition. The audit also covers statements outside that chain, including the one-interval consequences. The counts overlap between editions.

## Kernel replay

The eight full targets comprise `single_main`, `single_exceptional`, `improved_distribution`, `intervals_iff`, `manuscript_iff`, `manuscript_one`, `exceptional_rows` and `base_distribution`. The reading edition requests only `improved_distribution`.

| Uncompressed export | Bytes | Theorems including dependencies | leanchecker | leanchecker-paranoid |
|---|---:|---:|---|---|
| `distribution.jsonl` | 706,105,386 | 61,955 | Passed | Passed |
| `reading.jsonl` | 705,514,042 | 61,816 | Passed | Passed |

Both checkers come from the same Lean release. Both exports used only `propext`, `Classical.choice` and `Quot.sound`. The uncompressed files checked here have the following SHA-256 digests.

```text
7b69a9be6ca6bddf998ba4d3e7655184b89a795e0389073724770cbb9adeb315  distribution.jsonl
b3733f77db2d478e787942f1beff53be603ac37211510ef3168213e4ce6892cf  reading.jsonl
```

Each replay kit was separately extracted and its internal checksums verified. Running `replay.py` with the default kernel in each extracted directory succeeded without a source checkout or Mathlib on the Lean search path. These digests identify particular exports. Both uncompressed files matched the previous review exports byte for byte. Rebuilding on another system may produce different digests.

## Paper and reader

Tectonic compiled a separate copy of the LaTeX source using cached packages. All 20 pages matched the supplied PDF at 108 dpi. The byline reads Rui Zhao, Independent Researcher. The PDF author is Rui Zhao, and the first page links to CC BY 4.0. Theorem 1 and Corollary 1 are on page 1. All 24 numbered equations have the expected destinations and all 123 internal links resolve. Fontconfig reported a missing system default configuration. All 25 PDF fonts are embedded.

In an offline browser the two screen widths, two languages and two editions gave 192 equation selections. The checks also covered search, filters, dependencies, history and the two contexts of `improvedSplit`. The reader also displayed the embedded software licence offline. The citation file passed CFF 1.2.0 schema validation, with separate licence entries for the software and paper.

## Failure checks

Lean rejected a test signature in which the strict upper limit on the level in `single_main` was replaced by an inclusive one. This test concerns the signature comparison alone. The PDF test also rejected the preceding PDF without a named author. In a disposable checkout the checks detected an extra file, a changed dependency revision, an altered modulus range and a broken document link.

## Scope

The kernel checks the formal statements under their definitions. In particular, the proof uses an intermediate exponent strictly between the chosen level and the selection exponent. The [index](../docs/theorem-map.md) explains this margin. The historical comparison, the exposition and the separate cardinality calculation in Section 7.2 are outside the kernel checks. There has been no external peer review.
