import TotalCost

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
open scoped ArithmeticFunction.zeta


variable {ι : Type*} {W : Finset ι} {d u : ι → ℂ} {C M U : ℝ}

lemma dual_exponent (col : ∀ z ∈ W, ‖u z‖^2 ≤ M) (mp : 0 ≤ M)
    (mass : (∑ z ∈ W, ‖u z‖^2) ≤ U) :
    (∑ z ∈ W, ‖u z‖^(31/15:ℝ)) ≤ U*M^(1/30:ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ M^(1/30:ℝ)))
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (sq_nonneg _) (col z hz) (by norm_num : (0:ℝ) ≤ 1/30)) (sq_nonneg _))
  rw [← rpow_natCast_mul (norm_nonneg _),← rpow_natCast (‖u z‖) 2,
    ← rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
  norm_num

/-- Finite dual estimate with the two operator bounds in squared form. -/
theorem dual_test (moment : (∑ z ∈ W, ‖d z‖^(31/16:ℝ)) ≤ C)
    (mass : (∑ z ∈ W, ‖u z‖^2) ≤ U) (col : ∀ z ∈ W, ‖u z‖^2 ≤ M) (mp : 0 ≤ M) :
    ‖∑ z ∈ W, d z * u z‖^2 ≤ C^(32/31:ℝ) * U^(30/31:ℝ) * M^(1/31:ℝ) := by
  have cp : 0 ≤ C := le_trans (by positivity) moment
  have up : 0 ≤ U := le_trans (by positivity) mass
  have pq : HolderConjugate (31/16:ℝ) (31/15) := holderConjugate_iff.mpr (by norm_num)
  have h := inner_le_Lp_mul_Lq_of_nonneg (f:=fun z => ‖d z‖) (g:=fun z => ‖u z‖) W pq
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  have n := norm_sum_le W (fun z => d z*u z)
  simp only [norm_mul] at n
  have t := (n.trans h).trans (mul_le_mul
    (rpow_le_rpow (by positivity) moment (by norm_num))
    (rpow_le_rpow (by positivity) (dual_exponent col mp mass) (by norm_num))
    (by positivity) (by positivity))
  refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans_eq ?_
  rw [mul_pow,← rpow_mul_natCast cp,← rpow_mul_natCast (by positivity : 0 ≤ U*M^(1/30:ℝ)),
    mul_rpow up (by positivity),← rpow_mul mp,← mul_assoc]
  norm_num

end
end GoldbachReview
