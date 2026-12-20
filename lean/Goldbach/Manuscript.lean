import IntervalSupremum

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open MeasureTheory

open Filter


open scoped ArithmeticFunction.vonMangoldt
variable {X A b θ P B D : ℝ} {N q a R n : ℕ} {I : Set ℝ}

/-- The row norm of (1). Take both suprema before summing over the moduli. -/
def manuscriptNorm (X θ b : ℝ) :=
  √((∑ N ∈ rows X, (∑ q ∈ moduli X θ,
    (q.divisors.card:ℝ)^b * maxDeviation X N q)^2) / X)

theorem manuscript_iff (xp : 0 < X) (bp : 0 ≤ B) :
    manuscriptNorm X θ b ≤ B ↔ rowEstimate twoErrors X θ b B := by
  rw [manuscriptNorm,Real.sqrt_le_left bp,div_le_iff₀ xp,mul_comm (B^2)]
  change (∑ n ∈ rows X, rowError X θ b (maxDeviation X) n ^ 2) ≤ X*B^2 ↔ _
  constructor
  · intro m
    refine ⟨maxDeviation X,?_,m⟩
    intro n hn q hq
    have ev := (mem_filter.mp hn).2
    have qp : 0 < q := (mem_Icc.mp hq).1
    exact ⟨maxDeviation_nonneg X ev qp,(maxDeviation_iff ev qp).mp le_rfl⟩
  · rintro ⟨E,h,m⟩
    refine (sum_le_sum fun n hn => ?_).trans m
    have ev := (mem_filter.mp hn).2
    refine pow_le_pow_left₀ (sum_nonneg fun q hq => mul_nonneg (by positivity)
      (maxDeviation_nonneg X ev (mem_Icc.mp hq).1)) (sum_le_sum fun q hq => ?_) 2
    exact mul_le_mul_of_nonneg_left ((maxDeviation_iff ev (mem_Icc.mp hq).1).mpr
      (h n hn q hq).2) (by positivity)

/-- Equation (1), stated with the normalized square root and the actual maximum
    over admissible residues of the supremum over pairs of real intervals. -/
theorem manuscript_one (tp : 0 < θ) (th : θ < 1/2) (ap : 0 < A) (bp : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      manuscriptNorm X θ b ≤ C*X/log X^A := by
  obtain ⟨C,cp,h⟩ := improved_distribution θ tp th A b ap bp
  refine ⟨C,cp,?_⟩
  filter_upwards [h] with X v
  have xp : 0 < X := by linarith [v.1]
  have lp := log_pos v.1
  exact ⟨v.1,(manuscript_iff xp (by positivity : 0 ≤ C*X/log X^A)).mpr v.2⟩

end
end GoldbachReview
