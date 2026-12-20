import RecoverFourier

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

def recoverLoss (X : ℝ) := 1000 * (1 + log (2*X)^3)

lemma recoverLoss_log : LogBound recoverLoss :=
  (LogBound.const (by norm_num : (0:ℝ) ≤ 1000)).mul
    ((LogBound.const zero_le_one).add (LogBound.twice.pow 3))

lemma recover_loss_bounds (x1 : 1 ≤ X) (lg : 1 ≤ log (2*X)) :
    8 * √X * log (2*X)^3 + 100 * log (2*X)^2 ≤ recoverLoss X * √X ∧
    100 * (log (2*X)^2 + 1) ≤ recoverLoss X := by
  have u := Real.one_le_sqrt.mpr x1
  have v := pow_le_pow_right₀ lg (by decide : 2 ≤ 3)
  have h := le_mul_of_one_le_right (sq_nonneg (log (2*X))) u
  have k := mul_le_mul_of_nonneg_right v (Real.sqrt_nonneg X)
  unfold recoverLoss
  constructor <;> nlinarith [sq_nonneg (log (2*X))]

lemma recover_sparse (tp : 0 ≤ θ) (th : θ < 1/2) (dp : 0 ≤ D) :
    ∀ᶠ X : ℝ in atTop, ∀ q ∈ moduli X θ,
      recoverLoss X * √X ≤ 1/(q:ℝ) * (X/log X^D) := by
  obtain ⟨C,cp,h⟩ := recoverLoss_log
  filter_upwards [h,major_BV_range tp th cp dp,eventually_gt_atTop 1] with X l r x
  intro q hq
  have xp : 0 < X := by linarith
  have lp := log_pos x
  have p : 0 < q := (mem_Icc.mp hq).1
  have u : (q:ℝ) ≤ X^θ :=
    (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
  rw [one_div,← div_eq_inv_mul, le_div_iff₀' (by positivity),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul u l.2 l.1 (by positivity)).trans r.2.1) (Real.sqrt_nonneg X)).trans_eq ?_
  rw [div_mul_eq_mul_div,Real.mul_self_sqrt xp.le]

lemma recover_round {t : ℝ} (h : 1 ≤ t) :
    1 ≤ ⌊t⌋₊ ∧ t ≤ 4 * (⌊t⌋₊:ℝ) := by
  have h1 := (Nat.one_le_floor_iff t).mpr h
  have h2 : (1:ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast h1
  exact ⟨h1,by linarith [Nat.lt_floor_add_one t]⟩

/-- A fixed logarithmic bandwidth suffices for the two smoothing errors. -/
lemma recover_smooth (dp : 0 ≤ D) :
    ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
      ∀ᶠ X : ℝ in atTop, recoverLoss X * log X^D ≤ √(⌊log X^P⌋₊:ℝ) := by
  obtain ⟨C,cp,h⟩ := (LogBound.const (by norm_num : (0:ℝ) ≤ 2)).mul recoverLoss_log
  refine ⟨2*(C+D),by positivity,?_⟩
  intro P ph
  filter_upwards [h,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X l lg
  have lp : 0 < log X := by linarith
  have pp : 0 ≤ P := by linarith
  have r := (recover_round (Real.one_le_rpow lg pp)).2
  have s : 2 * (recoverLoss X * log X^D) ≤ √(log X^P) := by
    rw [← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_mul lp.le]
    refine (mul_le_mul_of_nonneg_right l.2 (by positivity : 0 ≤ log X^D)).trans ?_
    rw [← rpow_add lp]
    exact rpow_le_rpow_of_exponent_le lg (by linarith)
  have u := Real.sqrt_le_sqrt r
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)] at u
  linarith

end
end GoldbachReview
