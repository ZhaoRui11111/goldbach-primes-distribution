import PickedMoment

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


def LogBound (f : ℝ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
  0 ≤ f X ∧ f X ≤ log X ^ C

variable {f g : ℝ → ℝ}

lemma LogBound.const {a : ℝ} (ha : 0 ≤ a) : LogBound (fun _ => a) := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop a)] with X x
  exact ⟨ha,by simpa using x⟩

lemma LogBound.lg : LogBound log := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [eventually_ge_atTop 1] with X x
  exact ⟨log_nonneg x,by simp⟩

lemma LogBound.twice : LogBound (fun X => log (2*X)) := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
    with X x y
  refine ⟨log_nonneg (by linarith),?_⟩
  rw [log_mul (by norm_num) (by linarith),rpow_two]
  nlinarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

lemma LogBound.add (a : LogBound f) (b : LogBound g) :
    LogBound (fun X => f X + g X) := by
  obtain ⟨A,ap,u⟩ := a
  obtain ⟨B,bp,v⟩ := b
  refine ⟨A+B+1,by positivity,?_⟩
  filter_upwards [u,v,tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with X h t x
  have l : 1 ≤ log X := by linarith
  have p : 0 < log X := by linarith
  refine ⟨add_nonneg h.1 t.1,?_⟩
  rw [rpow_add p,rpow_one]
  have m := h.2.trans (rpow_le_rpow_of_exponent_le l (le_add_of_nonneg_right bp))
  have n := t.2.trans (rpow_le_rpow_of_exponent_le l (le_add_of_nonneg_left ap))
  exact (add_le_add m n).trans ((mul_two _).symm.le.trans
    (mul_le_mul_of_nonneg_left x (by positivity)))

lemma LogBound.mul (a : LogBound f) (b : LogBound g) :
    LogBound (fun X => f X * g X) := by
  obtain ⟨A,ap,u⟩ := a
  obtain ⟨B,bp,v⟩ := b
  refine ⟨A+B,add_nonneg ap bp,?_⟩
  filter_upwards [u,v,eventually_gt_atTop 1] with X h t x
  rw [rpow_add (log_pos x)]
  exact ⟨mul_nonneg h.1 t.1,mul_le_mul h.2 t.2 t.1 (h.1.trans h.2)⟩

lemma LogBound.rpow (a : LogBound f) {p : ℝ} (hp : 0 ≤ p) :
    LogBound (fun X => f X ^ p) := by
  obtain ⟨A,ap,u⟩ := a
  refine ⟨A*p,mul_nonneg ap hp,?_⟩
  filter_upwards [u,eventually_ge_atTop 1] with X h x
  rw [Real.rpow_mul (log_nonneg x)]
  exact ⟨Real.rpow_nonneg h.1 _,Real.rpow_le_rpow h.1 h.2 hp⟩

lemma LogBound.pow (a : LogBound f) (n : ℕ) : LogBound (fun X => f X ^ n) := by
  simpa only [Real.rpow_natCast] using a.rpow (Nat.cast_nonneg n)

end
end GoldbachReview
