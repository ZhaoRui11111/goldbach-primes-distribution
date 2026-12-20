import TailCircle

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


variable {θ : ℝ}

/-- Far frequencies for the clipped, periodically extended real remainder. -/
theorem circle_tail (gp : 0 ≤ G) (bp : 0 ≤ B) (σ : ℝ) : CircleTail G B σ := by
  filter_upwards [tail_scale_eventually bp,primeWidth_bounds gp] with X h w
  exact h.far_R w.1 w.2.1 σ

/-- The same parameter choices supply the two-direction decomposition and
    the unconditional minor-arc estimate for every sufficiently large P. -/
theorem tail_minor_target (gp : 0 ≤ G) (th : θ < 1/2) :
    ∃ B ν σ P₀ : ℝ, 0 < B ∧ max θ (2/5) < ν ∧ ν < 1/2 ∧ 0 < σ ∧ 4*G < P₀ ∧
      CircleTail G B σ ∧ ∀ P : ℝ, P₀ ≤ P →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, MinorReduction X θ G B σ P ((ν+θ)/2) ε) ∧
          MinorGoal θ G P := by
  obtain ⟨B,ν,σ,P₀,p,v,w,s,k,u⟩ := minor_target gp th
  have t := circle_tail gp p.le σ
  exact ⟨B,ν,σ,P₀,p,v,w,s,k,t,fun P hp => ⟨(u P hp).1,(u P hp).2 t⟩⟩

theorem minor_unconditional (gp : 0 ≤ G) (th : θ < 1/2) :
    ∃ P₀ : ℝ, 4*G < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → MinorGoal θ G P := by
  obtain ⟨_,_,_,P₀,_,_,_,_,p,_,u⟩ := tail_minor_target gp th
  exact ⟨P₀,p,fun P hp => (u P hp).2⟩

end
end GoldbachReview
