import TailKernel

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

namespace GoldbachReview

open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open MeasureTheory



variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}


def tailKeyCost (X : ℝ) := (300*(1+log X))^10

structure TailScale (X B : ℝ) : Prop where
  large : 8388608 ≤ X
  allowance : Allowance X (X^(1/2:ℝ))
  height : ∀ (q : ℕ) [NeZero q] (F : ℝ), 1 ≤ F → (q:ℝ)*F ≤ X^(1/2:ℝ) →
    HeightWindow q (windowHeight X F B) X (X^(1/2:ℝ)) (q*F)
  kernel : tailKernelCost ≤ X
  source : fixedLoss X ≤ X
  keys : tailKeyCost X ≤ X
  fold : foldCost X ≤ X

lemma tail_log_cost {f : ℝ → ℝ} (p : LogBound f) : ∀ᶠ X : ℝ in atTop, f X ≤ X := by
  obtain ⟨C,_,b⟩ := p
  filter_upwards [b,shift_log_absorb C zero_lt_one] with X h l
  exact h.2.trans (by simpa using l)

lemma tail_scale_eventually (bp : 0 ≤ B) : ∀ᶠ X : ℝ in atTop, TailScale X B := by
  have d : LogBound fixedLoss := (LogBound.const (show
      0 ≤ sieveConst * (8388608+1) * 8388608 by have := sieveConst_pos; positivity)).mul
    meanLoss_bound
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have r : LogBound tailKeyCost :=
    ((LogBound.const (by norm_num : (0:ℝ) ≤ 300)).mul l).pow 10
  have e : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [eventually_ge_atTop 8388608,eventuallyAllowance e le_rfl,
    window_eventually bp e,eventually_ge_atTop tailKernelCost,
    tail_log_cost d,tail_log_cost r,tail_log_cost foldCost_log] with X a b c k f m n
  exact ⟨a,b,c,k,f,m,n⟩

lemma TailScale.scale (h : TailScale X B) : 1 < X := h.allowance.scale

lemma TailScale.pos (h : TailScale X B) : 0 < X := zero_lt_one.trans h.scale

lemma tail_source_limit (xp : 1 < X) (fp : 1 ≤ F) : (maxSource X F:ℝ) ≤ X :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) fp).trans
    ((from_window xp fp le_rfl).trans (rpow_le_self_of_one_le xp.le (by norm_num)))

end
end GoldbachReview
