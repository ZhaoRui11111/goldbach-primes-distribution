# Authorship and licences

Copyright © 2026 Rui Zhao, Independent Researcher.

## Original contributions

- **Paper.** The manuscript *A mean-square estimate for Goldbach primes in arithmetic progressions*, its LaTeX source and its PDF are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) (CC BY 4.0). The same terms apply to excerpts from the paper. See the [legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en).
- **Software.** Rui Zhao licenses the original Lean sources, verification tools, proof reader, build files and accompanying software documentation under the [Apache License, Version 2.0](LICENSE) (Apache-2.0). This also covers the author's own contributions to the Lean exports. The licence text accompanies the source and both replay kits.

The English name for citation is **Rui Zhao** (Zhao, Rui). The author's Chinese name is 赵瑞.

## Third-party material

The build uses [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/680ebf45ebb457afe32867228463c8252986ad54/lean) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) at fixed commits. Goldbach Proofs supplies, among other inputs, the maximal Bombieri–Vinogradov theorem. The upstream authors are independent of this paper.

The [Lake manifest](lean/lake-manifest.json) records the transitive packages. Exported proofs include declarations from Lean and these libraries. Their own terms continue to apply. See [third-party notices](third-party/README.md) for the revisions and licence texts. Neither the Lean executable nor the external source trees are included in the source archive.

## Research and writing

OpenAI Codex assisted with developing the argument, checking estimates, running finite tests, formalising the mathematics in Lean, preparing the manuscript and building the companion materials. The paper records this involvement. The kernel checks the exported declarations. Priority and the correspondence between the formal statements and the exposition remain matters for external review.
