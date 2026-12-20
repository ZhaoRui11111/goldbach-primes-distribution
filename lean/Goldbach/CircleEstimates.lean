import MinorTarget
import MainArcBessel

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



/-- One choice of parameters for the full-length problem. The row bound
    on the major arcs and the reductions on the minor arcs are unconditional.
    The last two implications expose the remaining analytic inputs. -/
theorem circle_estimates {θ A b G : ℝ} (tp : 0 < θ) (th : θ < 1/2)
    (ap : 0 < A) (bp : 0 ≤ b) (gp : 0 ≤ G) :
    ∃ B ν σ P₀ : ℝ, 0 < B ∧ max θ (2/5) < ν ∧ ν < 1/2 ∧ 0 < σ ∧ 4*G < P₀ ∧
    ∀ P : ℝ, P₀ ≤ P →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, MinorReduction X θ G B σ P ((ν+θ)/2) ε) ∧
      (∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ log X^P/(2*X) →
        rowEstimate (mainArcErrors (log X^P) t) X θ b
          (mainArcRowConstant b * X/log X^(A+2))) ∧
      (CircleTail G B σ → MinorGoal θ G P) ∧
      (MainArcMinorRowGoal θ A b P → FullRowGoal θ A b P) := by
  obtain ⟨B,ν,σ,P₁,k,l,u,s,p,h⟩ := minor_target gp th
  let R := (mainArcExponent b:ℝ) + (A+2)
  refine ⟨B,ν,σ,max P₁ (2*R),k,l,u,s,p.trans_le (le_max_left ..),?_⟩
  intro P hP
  obtain ⟨m,n⟩ := h P ((le_max_left ..).trans hP)
  have z : R ≤ P/2 := by linarith [(le_max_right ..).trans hP]
  exact ⟨m,mainArcRows tp.le th bp ap.le z,n,mainArcFull_of_minor tp.le th bp ap.le z⟩


end
end GoldbachReview
