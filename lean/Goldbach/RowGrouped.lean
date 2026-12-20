import RowPower

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open MeasureTheory

variable {q d a h j N Q : ℕ} {X T t θ b A G P : ℝ}


def rowReducedEnergy (X T t : ℝ) (Q : ℕ) :=
  ∑ d ∈ Icc 1 Q, ∑ a ∈ rowNumerators d, (tau d)⁻¹ * rowPower X T t d a

lemma rowReducedEnergy_nonneg (X T t : ℝ) (Q : ℕ) :
    0 ≤ rowReducedEnergy X T t Q := by
  exact sum_nonneg fun d _ => sum_nonneg fun a _ =>
    mul_nonneg (by unfold tau; positivity) (rowPower_nonneg X T t d a)

lemma rowReducedEnergy_form (X θ T t : ℝ) :
    X * rowReducedEnergy X T t ⌊X^θ⌋₊ =
      minorForm X θ T t (primeSquare X) (primeSquare X) := rfl

theorem rowGrouped_square (X T t : ℝ) (Q : ℕ) (b : ℝ) :
    rowGrouped X T t Q b ^ 2 ≤ rowWeightMoment Q b * rowReducedEnergy X T t Q := by
  let f := fun d => rowMultiplicity Q b d * √(tau d)
  let g := fun d a => √((tau d)⁻¹ * rowPower X T t d a)
  have eq₁ (d a : ℕ) (hd : d ∈ Icc 1 Q) :
      f d * g d a = rowMultiplicity Q b d * √(rowPower X T t d a) := by
    have hd' : 0 < tau d := zero_lt_one.trans_le (tau_ge_one_major (mem_Icc.mp hd).1)
    unfold f g
    rw [mul_assoc,← Real.sqrt_mul hd'.le,← mul_assoc,mul_inv_cancel₀ hd'.ne',one_mul]
  have eq₂ (d : ℕ) : f d^2 = tau d * rowMultiplicity Q b d ^ 2 := by
    unfold f
    rw [mul_pow,Real.sq_sqrt (by unfold tau; positivity),mul_comm]
  have eq₃ (d a : ℕ) : g d a ^ 2 = (tau d)⁻¹ * rowPower X T t d a :=
    Real.sq_sqrt (mul_nonneg (by unfold tau; positivity) (rowPower_nonneg _ _ _ _ _))
  have e : rowGrouped X T t Q b =
      ∑ d ∈ Icc 1 Q, ∑ a ∈ rowNumerators d, f d * g d a :=
    sum_congr rfl fun d hd => sum_congr rfl fun a _ => (eq₁ d a hd).symm
  have h := sum_mul_sq_le_sq_mul_sq ((Icc 1 Q).sigma (fun d => rowNumerators d))
    (fun i => f i.1) (fun i => g i.1 i.2)
  simp only [sum_sigma,eq₂,eq₃] at h
  rw [e]
  exact h

theorem rowGrouped_scaled (xp : 0 < X) (θ T t b : ℝ) :
    X * rowGrouped X T t ⌊X^θ⌋₊ b ^ 2 ≤
      rowWeightMoment ⌊X^θ⌋₊ b * minorForm X θ T t (primeSquare X) (primeSquare X) := by
  rw [← rowReducedEnergy_form,mul_left_comm (rowWeightMoment _ _)]
  exact mul_le_mul_of_nonneg_left (rowGrouped_square _ _ _ _ _) xp.le

end GoldbachReview
end
