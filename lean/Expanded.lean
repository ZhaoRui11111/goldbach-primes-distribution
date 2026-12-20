import Audit

open GoldbachReview Finset Filter Real MeasureTheory
open scoped Classical

/- Expand every quantifier and weight in the two-interval statement. -/
example :
    ∀ θ : ℝ, 0 < θ → θ < 1/2 →
    ∀ A b : ℝ, 0 < A → 0 ≤ b → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop, 1 < X ∧ ∃ E : ℕ → ℕ → ℝ,
      (∀ N ∈ (Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even, ∀ q ∈ Icc 1 ⌊X^θ⌋₊,
        0 ≤ E N q ∧
        ∀ a : ℕ, (a < q ∧ a.Coprime q ∧ (N+q-a).Coprime q) →
        ∀ I J : Set ℝ, (I.OrdConnected ∧ I ⊆ Set.Ioc 0 (2*X)) →
          (J.OrdConnected ∧ J ⊆ Set.Ioc 0 (2*X)) →
          |(∑ p ∈ Icc 1 N,
              if p.Prime ∧ (N-p).Prime ∧ Nat.ModEq q p a ∧
                (p:ℝ) ∈ I ∧ ((N-p:ℕ):ℝ) ∈ J
              then log p * log (N-p : ℕ) else 0) -
            ((∏' p : Nat.Primes, (1 - (if p.val ∣ N then 1 else 2)/(p.val:ℝ)) /
              (1-1/(p.val:ℝ))^2) /
              (q * ∏ p ∈ q.primeFactors, (1 - (if p ∣ N then 1 else 2)/(p:ℝ)))) *
             volume.real (I ∩ (fun t : ℝ => (N:ℝ)-t) ⁻¹' J)| ≤ E N q) ∧
      (∑ N ∈ (Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even,
        (∑ q ∈ Icc 1 ⌊X^θ⌋₊, (q.divisors.card:ℝ)^b * E N q)^2)
        ≤ X * (C*X/(log X)^A)^2 :=
  improved_distribution

/- D(N,q) on page 1 is the least upper bound over a SINGLE real interval.
   This example checks its equality with the two-window definition used in Lean. -/
example (X : ℝ) (N q : ℕ) (ev : Even N) (qp : 0 < q) (nx : (N:ℝ) ≤ 2*X) :
    IsLUB {d : ℝ | ∃ a : ℕ, admissible N q a ∧ ∃ J : Set ℝ, J.OrdConnected ∧
      J ⊆ Set.Ioo 0 (N:ℝ) ∧ d = |repOne N q a J - predicted N q J|}
      (maxDeviation X N q) := by
  have bound (d : ℝ) : maxDeviation X N q ≤ d ↔ oneErrors X N q d :=
    (maxDeviation_iff ev qp).trans (intervals_iff nx)
  constructor
  · rintro _ ⟨a,ha,J,hJ,sub,rfl⟩
    exact (bound _).mp le_rfl a ha J hJ sub
  · intro d hd
    exact (bound d).mpr fun a ha J hJ sub => hd ⟨a,ha,J,hJ,sub,rfl⟩

/- Expand the row normalisation and the exceptional set without using their aliases. -/
example (θ A b : ℝ) (hp : 0 < θ) (hh : θ < 1/2) (ap : 0 < A) (bp : 0 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      √((∑ N ∈ (Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even,
        (∑ q ∈ Icc 1 ⌊X^θ⌋₊, (q.divisors.card:ℝ)^b * maxDeviation X N q)^2) / X)
          ≤ K * X / log X ^ A :=
  manuscript_one hp hh ap bp

example (θ b B C : ℝ) (hp : 0 < θ) (hh : θ < 1/2) (bp : 0 ≤ b)
    (hB : 0 < B) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      ((((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even).filter fun N =>
        X / log X ^ B < ∑ q ∈ Icc 1 ⌊X^θ⌋₊,
          (q.divisors.card:ℝ)^b * maxDeviation X N q).card : ℝ) ≤ K * X / log X ^ C :=
  exceptional_rows hp hh bp hB hC

/- In the paper's formulation D(N,q) has no X argument. These examples
   expand the two final statements using only the single-interval discrepancy. -/
example (θ A b : ℝ) (hp : 0 < θ) (hh : θ < 1/2) (ap : 0 < A) (bp : 0 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      √((∑ N ∈ (Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even,
        (∑ q ∈ Icc 1 ⌊X^θ⌋₊, (q.divisors.card:ℝ)^b * paperD N q)^2) / X)
          ≤ K * X / log X ^ A :=
  single_main hp hh ap bp

example (θ b B C : ℝ) (hp : 0 < θ) (hh : θ < 1/2) (bp : 0 ≤ b)
    (hB : 0 < B) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      ((((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even).filter fun N =>
        X / log X ^ B < ∑ q ∈ Icc 1 ⌊X^θ⌋₊,
          (q.divisors.card:ℝ)^b * paperD N q).card : ℝ) ≤ K * X / log X ^ C :=
  single_exceptional hp hh bp hB hC

#check GoldbachReview.single_main
#check GoldbachReview.single_exceptional
#check GoldbachReview.improved_distribution
#check GoldbachReview.intervals_iff
#check GoldbachReview.manuscript_iff
#check GoldbachReview.manuscript_one
#check GoldbachReview.exceptional_rows
#check GoldbachReview.base_distribution
