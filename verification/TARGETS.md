# Statements for kernel replay

**Rui Zhao · Revision 5 · Lean 4.36.0 · 1.0.0-rc.3**

The full export requests eight declarations in `GoldbachReview`. The reading export requests only `improved_distribution`, proved in a separate arrangement of the same argument. Each file also includes the dependencies required for replay. The names below identify related statements, not eight independent proofs.

## Statements on the first page

In `SingleInterval.lean` the set `paperDeviations N q` ranges over admissible residues and single real intervals in $(0,N)$. Its supremum `paperD N q` depends only on $N,q$. The main term uses the cardinality of the admissible residues. The equality with the Euler factor definition is `row_admissible_card`. The auxiliary lemma `paperD_eq` identifies the supremum with `maxDeviation X N q` for even $N\le 2X$ and $q>0$.

```lean
def paperRow (X θ b : ℝ) (N : ℕ) :=
  ∑ q ∈ Icc 1 ⌊X^θ⌋₊, (q.divisors.card : ℝ)^b * paperD N q

theorem single_main {θ A b : ℝ} (tp : 0 < θ) (th : θ < 1/2)
    (ap : 0 < A) (bp : 0 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      √((∑ N ∈ (Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even, paperRow X θ b N ^ 2) / X) ≤
        K * X / log X ^ A

theorem single_exceptional {θ b B C : ℝ} (tp : 0 < θ) (th : θ < 1/2)
    (bp : 0 ≤ b) (hp : 0 < B) (cp : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      ((((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even).filter fun N =>
        X / log X ^ B < paperRow X θ b N).card : ℝ) ≤ K * X / log X ^ C
```

## Two intervals, the norm and the special case

`ImprovedGoal` quantifies over every fixed $0<\theta<1/2$. For each pair $N,q$, one error bound applies to all admissible residues and both intervals. `BaseGoal` specialises this to $3/7$. The statement `intervals_iff` identifies the two choices of interval constraints. The remaining three statements identify the explicit norm, bound it and count the exceptional targets.

```lean
theorem improved_distribution : ImprovedGoal

theorem intervals_iff {X e : ℝ} {N q : ℕ} (hn : (N:ℝ) ≤ 2*X) :
    twoErrors X N q e ↔ oneErrors X N q e

theorem manuscript_iff {X b θ B : ℝ} (xp : 0 < X) (bp : 0 ≤ B) :
    manuscriptNorm X θ b ≤ B ↔ rowEstimate twoErrors X θ b B

theorem manuscript_one {A b θ : ℝ} (tp : 0 < θ) (th : θ < 1/2) (ap : 0 < A) (bp : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      manuscriptNorm X θ b ≤ C*X/log X^A

theorem exceptional_rows {b θ B C : ℝ} (tp : 0 < θ) (th : θ < 1/2)
    (bp : 0 ≤ b) (hp : 0 < B) (cp : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      ((exceptionalRows X θ b B).card:ℝ) ≤ K*X/log X^C

theorem base_distribution : BaseGoal
```

The source verification runner checks these eight signatures against the full edition in Lean. In the source archive, `lean/Expanded.lean` checks the expanded statements and prints the eight types. The replay script checks target names, the two goal aliases where present, metadata, axioms and the supplied digest. Lean's kernel checks the declarations contained in the file. A comparison with the paper still requires reading the definitions.
