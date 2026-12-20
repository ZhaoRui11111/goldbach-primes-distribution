import RecoverRows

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

/-- All interval choices stay inside their own (N,q) before taking the weighted sum.
    The bandwidth is chosen independently of X and may be increased arbitrarily. -/
theorem recover_outcome (win : WindowRecovery) (tp : 0 ≤ θ) (th : θ < 1/2)
    (ap : 0 < A) (b : ℝ) :
    ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → FullRowGoal θ A b P →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
        rowEstimate oneErrors X θ b (K*X/log X^A) := by
  let D := (mainArcExponent b:ℝ)+A
  have dp : 0 ≤ D := by unfold D; positivity
  obtain ⟨P₀,p,h⟩ := recover_smooth dp
  refine ⟨P₀,p,?_⟩
  rintro P ph ⟨C,cp,u⟩
  have pp := p.trans ph
  refine ⟨recoverConstant C b,by unfold recoverConstant; positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    recover_sparse tp th dp,h P ph,recover_weight_total pp,u] with X x lg sp sm w t
  have xp : 0 < X := by linarith
  have rp := (recover_round (Real.one_le_rpow lg pp)).1
  have rt : (⌊log X^P⌋₊:ℝ) ≤ log X^P := Nat.floor_le (by positivity)
  refine ⟨x,recover_rows win x lg th (le_refl D) rp sp sm w C ?_⟩
  exact fun j hj => t (recoverFreq X j) (fejer_frequency xp rt hj)

end
end GoldbachReview
