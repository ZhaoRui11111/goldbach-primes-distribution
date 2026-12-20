# A mean-square estimate for Goldbach primes in arithmetic progressions

[Paper (PDF)](paper/main.pdf) · [Explore the proof](https://zhaorui11111.github.io/goldbach-primes-distribution/) · [Verify with Lean](verification/README.md) · [Downloads](https://github.com/ZhaoRui11111/goldbach-primes-distribution/releases/tag/v1.0.0-rc.3) · [中文](README.zh-CN.md)

**Rui Zhao** · Independent Researcher

Preprint, revision 5 · Lean formalisation 1.0.0-rc.3

[Theorem 1 in Lean](lean/Goldbach/SingleInterval.lean#L54) · [Corollary 1](lean/Goldbach/SingleInterval.lean#L71) · [Proof guide](docs/proof-guide.md) · [Verification record](verification/RESULTS.md) · [Ubuntu build](https://github.com/ZhaoRui11111/goldbach-primes-distribution/actions/runs/50649161454)

A *Goldbach prime* for an even integer $N$ is a prime $p$ such that $N-p$ is prime. We prove a mean-square estimate for their distribution in arithmetic progressions for every fixed $0<\vartheta<1/2$. The residue class and the interval may both be chosen **after $N$ and $q$ are known**. For instance, a sieve may prescribe $p\equiv N-h\pmod q$ for a fixed shift $h$ whenever that class is admissible.

## Theorem 1

Take even $N\in(X,2X]$. Count the ordered prime pairs $p+p'=N$ with $p\in J$ and $p\equiv a\pmod q$, assigning each pair weight $\log p\log p'$. For each $N,q$ let $D(N,q)$ be the supremum of the absolute difference between this sum and

$$
\frac{\mathfrak S(N)}{\psi_N(q)}\,|J|.
$$

Here $J$ ranges over real intervals in $(0,N)$, with either choice of endpoints, and $a$ ranges over residues satisfying $\gcd(a(N-a),q)=1$. The Goldbach singular series is $\mathfrak S(N)$, and $\psi_N(q)$ counts the admissible residues. Let $\tau(q)$ count the positive divisors of $q$. For any fixed $b\ge 0$, put

$$
E(N)=\sum_{1\le q\le X^\vartheta}\tau(q)^bD(N,q).
$$

For every fixed $A>0$ we have, as $X\to\infty$,

$$
\left(\frac{1}{X}\sum_{\substack{X<N\le 2X\\2\mid N}}E(N)^2\right)^{1/2}
\ll_{A,b,\vartheta}\frac{X}{(\log X)^A}.
$$

**Corollary 1.** For fixed $B,C>0$, at most $O_{B,C,b,\vartheta}(X/(\log X)^C)$ even integers in $(X,2X]$ have $E(N)>X/(\log X)^B$. The bound allows infinitely many exceptions as $X$ grows. The binary Goldbach conjecture and the endpoint $\vartheta=1/2$ remain open here. The error scale is $X$ even for short intervals.

## Relation to earlier estimates

For two fixed smooth weights, [Akeno, Theorem 1.1](https://arxiv.org/pdf/2606.29559v2#page=2) allows the class to depend on both $N$ and $q$ for every fixed exponent below $1/6$. For the binary prime sum, the present result keeps this order of maximisation up to any fixed exponent below $1/2$ and allows the interval to vary. [Section 1.1](paper/main.pdf#page=2) explains the change of scale and weights and compares other orders of summation. The more general convolutions treated by Akeno are outside the scope of this paper.

## Read the proof

| Question | Starting point |
|---|---|
| How do the printed and formal statements agree? | [Single interval](lean/Goldbach/SingleInterval.lean) · [Expanded quantifiers](lean/Expanded.lean) · [Exported statements](verification/TARGETS.md) |
| How does the argument work? | [Guide](docs/proof-guide.md) · [All 24 equations](docs/theorem-map.md) · [Source of the exponent restriction](paper/main.pdf#page=19) |
| Where is the main argument in Lean? | [Chapter 4](lean/Reading/G04Statement.lean) · [Chapter 29](lean/Reading/G29Distribution.lean) · [Full proof](lean/Goldbach/DistributionTheorem.lean) |

Open [docs/index.html](docs/index.html) in a local browser for a searchable offline reader. Try `eq 17` or `single_main`. The reading edition arranges the same argument in 29 chapters. Its main result uses two intervals. The full edition proves the equivalence and gives the one-interval norm and exceptional set from page 1.

## Verify

**With a replay kit.** Check the archive against the accompanying SHA-256 list and extract it. With Python 3.10+ and Lean 4.36.0 installed, run the matching command inside that kit. No Mathlib checkout is needed. The full kit requests eight related statements. The reading kit requests only `improved_distribution`.

```sh
# Full kit
python3 replay.py distribution.jsonl --paranoid

# Reading kit, in its own directory
python3 replay.py reading.jsonl --compact --paranoid
```

**From source.** Install Git, elan and Python 3.10+. Start in the project root. The cache step is optional. The final command builds both editions and checks the statements, audits, dependency graphs and finite tests.

```sh
python3 verification/snapshot.py --check
cd lean
lake exe cache get
cd ..
python3 verification/verify.py --graphs
```

On Windows use `python` in place of `python3`. The two editions share a namespace. From `lean/`, use `import Audit` and `import G29Distribution` in separate files. See the [verification guide](verification/README.md) for pinned dependencies, fresh exports and limits of the checks.

## Status and attribution

This preprint has not undergone external peer review. OpenAI Codex assisted with developing the argument, formalising it, testing the estimates and preparing the paper. For [questions and corrections](https://github.com/ZhaoRui11111/goldbach-primes-distribution/issues/new/choose), please include the version and the relevant equation or Lean declaration.

**Citation.** Rui Zhao. *A mean-square estimate for Goldbach primes in arithmetic progressions*. Preprint, revision 5, 2026. [BibTeX](CITATION.bib) · [CFF](CITATION.cff)

The [paper](paper/LICENSE.md) is available under CC BY 4.0. The original Lean code, tools and proof reader are licensed under [Apache 2.0](LICENSE). See [authorship and third-party terms](RIGHTS.md).
