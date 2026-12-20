import RecoverCost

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

def recoverMix (R : ℕ) (E : ℤ → ℕ → ℕ → ℝ) (N q : ℕ) :=
  ∑ j ∈ FejerFreq R, recoverWeight j * E j N q

lemma recover_mix_eq (X θ b : ℝ) (E : ℤ → ℕ → ℕ → ℝ) (N R : ℕ) :
    rowError X θ b (recoverMix R E) N =
    ∑ j ∈ FejerFreq R, recoverWeight j * rowError X θ b (E j) N := by
  simp only [rowError,recoverMix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun q _ => by ring

lemma recover_weight_pos (j : ℤ) : 0 ≤ recoverWeight j := by
  unfold recoverWeight; positivity

lemma recover_mix_sq (R : ℕ) (f : ℤ → ℝ) :
    (∑ j ∈ FejerFreq R, recoverWeight j * f j)^2 ≤
      (∑ j ∈ FejerFreq R, recoverWeight j) *
      ∑ j ∈ FejerFreq R, recoverWeight j * f j ^ 2 := by
  have h (j : ℤ) : √(recoverWeight j) * (√(recoverWeight j) * f j) =
      recoverWeight j * f j := by rw [← mul_assoc,Real.mul_self_sqrt (recover_weight_pos _)]
  simpa only [h,mul_pow,Real.sq_sqrt (recover_weight_pos _)] using
    sum_mul_sq_le_sq_mul_sq (FejerFreq R) (fun j => √(recoverWeight j))
      (fun j => √(recoverWeight j) * f j)

lemma recover_mix_total (xp : 0 < X) {E : ℤ → ℕ → ℕ → ℝ}
    (h : ∀ j ∈ FejerFreq R, (∑ n ∈ rows X, rowError X θ b (E j) n ^ 2) ≤ X * B^2)
    (w : ∑ j ∈ FejerFreq R, recoverWeight j ≤ log X^2) :
    (∑ n ∈ rows X, rowError X θ b (recoverMix R E) n ^ 2) ≤ X * (log X^2 * B)^2 := by
  let W := ∑ j ∈ FejerFreq R, recoverWeight j
  have p : 0 ≤ W := sum_nonneg fun j _ => recover_weight_pos j
  simp_rw [recover_mix_eq]
  refine (sum_le_sum fun n _ => recover_mix_sq R (fun j => rowError X θ b (E j) n)).trans ?_
  rw [← mul_sum,sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ W * ∑ j ∈ FejerFreq R, recoverWeight j * (X*B^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (h j hj) (recover_weight_pos j)) p
    _ = X * (W * B)^2 := by rw [← sum_mul]; unfold W; ring
    _ ≤ _ := by
      rw [mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p w 2) (sq_nonneg _)) xp.le

lemma recover_weight_total (pp : 0 ≤ P) :
    ∀ᶠ X : ℝ in atTop, ∑ j ∈ FejerFreq ⌊log X^P⌋₊, recoverWeight j ≤ log X^2 := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (10*(1+P)))]
    with X lg
  have g : 1 ≤ log X := by linarith
  have lp : 0 < log X := by linarith
  have h := Real.one_le_rpow g pp
  have r := (recover_round h).1
  have u : 0 < (⌊log X^P⌋₊:ℝ) := by exact_mod_cast r
  have d := log_le_log u (Nat.floor_le (zero_le_one.trans h))
  rw [log_rpow lp] at d
  refine (fejer_weight_sum r).trans ?_
  have n := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos lp) pp
  nlinarith [mul_le_mul_of_nonneg_right lg lp.le]

lemma recover_mix_rows (xp : 0 < X) (lp : 0 < log X) (C : ℝ)
    (w : ∑ j ∈ FejerFreq R, recoverWeight j ≤ log X^2)
    (h : ∀ j ∈ FejerFreq R, rowEstimate (fullErrors (recoverFreq X j)) X θ b
      (C*X/log X^(A+2))) :
    ∃ E : ℤ → ℕ → ℕ → ℝ,
      (∀ j ∈ FejerFreq R, ∀ n ∈ rows X, ∀ q ∈ moduli X θ, 0 ≤ E j n q ∧
        fullErrors (recoverFreq X j) X n q (E j n q)) ∧
      ∑ n ∈ rows X, rowError X θ b (recoverMix R E) n ^ 2 ≤ X * (C*X/log X^A)^2 := by
  unfold rowEstimate at h
  choose! E he me using h
  refine ⟨E,he,(recover_mix_total xp me w).trans_eq ?_⟩
  rw [rpow_add lp,Real.rpow_two]
  field_simp

end
end GoldbachReview
