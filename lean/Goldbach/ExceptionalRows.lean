import Manuscript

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

/-- Rows where the actual weighted sum in (1) exceeds X/(log X)^B. -/
def exceptionalRows (X θ b B : ℝ) :=
  (rows X).filter fun n => X/log X^B < rowError X θ b (maxDeviation X) n

lemma exceptional_mass (X θ b B : ℝ) (x1 : 1 < X) :
    ((exceptionalRows X θ b B).card:ℝ) * (X/log X^B)^2 ≤
      ∑ n ∈ rows X, rowError X θ b (maxDeviation X) n ^ 2 := by
  have xp : 0 < X := by linarith
  have lp := log_pos x1
  calc
    _ = ∑ _n ∈ exceptionalRows X θ b B, (X/log X^B)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ exceptionalRows X θ b B, rowError X θ b (maxDeviation X) n ^ 2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2.le 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => sq_nonneg _

/-- The Chebyshev corollary following (1) in the manuscript.
    The statement allows a sparse exceptional set. -/
theorem exceptional_rows {C : ℝ} (tp : 0 < θ) (th : θ < 1/2)
    (bp : 0 ≤ b) (hp : 0 < B) (cp : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      ((exceptionalRows X θ b B).card:ℝ) ≤ K*X/log X^C := by
  obtain ⟨k,hk,h⟩ := manuscript_one tp th (show 0 < B+C/2 by positivity) bp
  refine ⟨k^2,by positivity,?_⟩
  filter_upwards [h] with X hh
  have x1 := hh.1
  have xp : 0 < X := by linarith
  have lp := log_pos x1
  have m := hh.2
  rw [manuscriptNorm,Real.sqrt_le_iff,div_le_iff₀ xp] at m
  have u := (exceptional_mass X θ b B x1).trans m.2
  refine ⟨x1,le_of_mul_le_mul_right (u.trans_eq ?_) (by positivity : 0 < (X/log X^B)^2)⟩
  have r : (log X ^ (C/2))^2 = log X^C := by
    rw [sq,← rpow_add lp,add_halves]
  rw [rpow_add lp,div_pow,mul_pow,mul_pow,r]
  field_simp

end
end GoldbachReview
