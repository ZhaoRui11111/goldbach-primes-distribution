import RowDuality

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open MeasureTheory

variable {q d a h j N Q : ℕ} {X T t θ b A G P : ℝ}


lemma row_log_gain (lg : 1 ≤ log X)
    (gain : (rowLossExponent b:ℝ) + 2*(A+2) ≤ G) :
    log X^(rowLossExponent b) * log X^(-G) ≤ ((log X^(A+2))^2)⁻¹ := by
  have lp : 0 < log X := by linarith
  rw [← rpow_natCast,← rpow_add lp,← Real.rpow_mul_natCast lp.le,← Real.rpow_neg lp.le]
  exact rpow_le_rpow_of_exponent_le lg (by push_cast; linarith)

lemma row_energy_gain {C : ℝ} (cp : 0 < C) (x1 : 1 ≤ X) (lg : 1 ≤ log X)
    (th : θ < 1/2) (gain : (rowLossExponent b:ℝ) + 2*(A+2) ≤ G)
    (form : minorForm X θ T t (primeSquare X) (primeSquare X) ≤ C * log X^(-G)) :
    rowWeightMoment ⌊X^θ⌋₊ b * minorForm X θ T t (primeSquare X) (primeSquare X) ≤
      (2^(rowLossExponent b) * C) * ((log X^(A+2))^2)⁻¹ := by
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have le : (⌊X^θ⌋₊:ℝ) ≤ X :=
    (Nat.floor_le (by positivity : 0 ≤ X^θ)).trans (rpow_le_self_of_one_le x1 (by linarith))
  refine (mul_le_mul_of_nonneg_left form (rowWeightMoment_nonneg _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (rowWeightMoment_log x1 lg le b) (by positivity : 0 ≤ C * log X^(-G))).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (row_log_gain lg gain) (by positivity)

theorem row_minor_estimate {C : ℝ} (cp : 0 < C) (x1 : 1 ≤ X) (lg : 1 ≤ log X)
    (th : θ < 1/2) (gain : (rowLossExponent b:ℝ) + 2*(A+2) ≤ G)
    (form : minorForm X θ T t (primeSquare X) (primeSquare X) ≤ C * log X^(-G)) :
    rowEstimate (mainArcMinorErrors T t) X θ b
      (√(2^(rowLossExponent b) * C) * X / log X^(A+2)) := by
  have xp : 0 < X := by linarith
  refine ⟨rowMinorBound X T t, fun N _ _ hq =>
    rowMinorBound_valid xp (mem_Icc.mp hq).1 T t N,?_⟩
  refine (rowMinorBound_reduction xp θ T t b (rows X)).trans ?_
  refine (mul_le_mul_of_nonneg_left (row_energy_gain cp x1 lg th gain form)
    (by positivity : 0 ≤ X^3)).trans_eq ?_
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

end GoldbachReview
end
