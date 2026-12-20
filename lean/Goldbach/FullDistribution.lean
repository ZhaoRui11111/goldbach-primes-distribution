import TailOutcome
import RowOutcome
import RecoverOutcome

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

/-- Choose G before requesting the threshold for P. No analytic inputs remain.
    The estimate is uniform on the entire modulation interval for every P above it. -/
theorem full_distribution (tp : 0 < θ) (th : θ < 1/2) (ap : 0 < A) (bp : 0 ≤ b) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → FullRowGoal θ A b P := by
  let G := (rowLossExponent b:ℝ)+2*(A+2)
  have gp : 0 < G := by unfold G; positivity
  obtain ⟨P₁,p,m⟩ := minor_unconditional gp.le th
  let D := (mainArcExponent b:ℝ)+(A+2)
  refine ⟨max P₁ (2*D),lt_of_lt_of_le (by linarith : 0 < P₁) (le_max_left ..),?_⟩
  intro P hp
  have d := (le_max_right P₁ (2*D)).trans hp
  exact row_full_of_minorGoal tp.le th bp ap.le (by change D ≤ P/2; linarith)
    (le_refl G) (m P ((le_max_left ..).trans hp))

theorem distribution_of_windows (win : WindowRecovery) (tp : 0 < θ) (th : θ < 1/2) :
    distribution twoErrors θ := by
  rw [distribution_iff]
  intro A b ap bp
  obtain ⟨P₀,_,f⟩ := full_distribution tp th ap bp
  obtain ⟨P₁,_,g⟩ := recover_outcome win tp.le th ap b
  exact g (max P₀ P₁) (le_max_right ..) (f _ (le_max_left ..))

end
end GoldbachReview
