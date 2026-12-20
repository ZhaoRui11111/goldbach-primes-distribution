import ShiftReduction
import RemainderCircle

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


variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}
variable {G δ ν σ A C : ℝ}

structure MinorReduction (X θ G B σ P ρ ε : ℝ) : Prop where
  scale : 1 < X
  chosen : ChosenBound X θ G B σ P
  fourth : FourthBound X G B σ ρ ε
  integrable : IntegrableOn (fun x => circleR X G B σ x ^ 2) shiftDomain
  square : X * (∫ x in shiftDomain, circleR X G B σ x ^ 2) ≤ X^(-ρ+ε)
  compare : ∀ t : ℝ, |t| ≤ log X^P/(2*X) →
    minorForm X θ (log X^P) t (primeSquare X) (primeSquare X) ≤
      8000*log X^(-G-8) + 9 * RemainingForm X θ (log X^P) t G B σ

/-- The same coefficients, threshold and cutoff serve for (21), (23)
    and (24). Only the residual correlation remains in the comparison. -/
theorem improvedMinor (gp : 0 ≤ G) (th : θ < 1/2) :
    ∃ B ν σ P₀ : ℝ, 0 < B ∧ max θ (2/5) < ν ∧ ν < 1/2 ∧ θ < (ν+θ)/2 ∧
    0 < σ ∧ 4*G < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℝ in atTop, MinorReduction X θ G B σ P ((ν+θ)/2) ε := by
  obtain ⟨B,ν,δ,σ,A,C,bp,lo,hi,gap,_,sp,_,cp,h⟩ := improvedCircle gp th
  have r := h.mono fun _ m => m.1
  obtain ⟨P₀,p,u⟩ := chosen21 gp th cp r
  refine ⟨B,ν,σ,P₀,bp,lo,hi,gap,sp,p,?_⟩
  intro P hp ε ep
  filter_upwards [h,u P hp,remainder23 gp cp r ep,err24_absorb G] with X v a b k
  obtain ⟨g,f,_,fi,fb,m⟩ := v
  obtain ⟨i,z⟩ := remainder_square g.scale b
  refine ⟨g.scale,a,b,i,z,fun t tu => ?_⟩
  exact (replacement24 g.scale th.le a tu fi fb m).trans (add_le_add_left k _)

theorem minor_of_remaining {P ρ ε : ℝ}
    (h : ∀ᶠ X : ℝ in atTop, MinorReduction X θ G B σ P ρ ε)
    (k : ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ log X^P/(2*X) →
      RemainingForm X θ (log X^P) t G B σ ≤ log X^(-G)) :
    MinorGoal θ G P := by
  refine ⟨8009,by norm_num,?_⟩
  filter_upwards [h,k,tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X g b l
  intro _ t u
  exact (g.compare t u).trans (by
    have v := rpow_le_rpow_of_exponent_le l (show -G-8 ≤ -G by linarith)
    linarith only [v,b t u])


end
end GoldbachReview
