import MinorCut
import MinorSaving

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


variable {X G B σ ρ ε θ : ℝ} {U : ℝ → ℝ}

variable {P : ℝ}

/-- Exact remaining analytic input with the same choice of B and σ. -/
def CircleTail (G B σ : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, FarDecay X (circleR X G B σ)

theorem minor_of_decay (th : θ < 1/2) (ep : 0 < ε) (gap : θ-ρ+2*ε < 0)
    (h : ∀ᶠ X : ℝ in atTop, MinorReduction X θ G B σ P ρ ε)
    (f : CircleTail G B σ) : MinorGoal θ G P := by
  refine ⟨8621,by norm_num,?_⟩
  filter_upwards [h,f,eventually_ge_atTop 2,minor_mid ep θ,minor_dc_log th G,
    log_against_power G gap,log_against_power G (by norm_num : (-18:ℝ)<0),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X m far xp mid dc b c lg
  have lm : MemLp (circleR X G B σ) 2 shiftMeasure := by
    apply (memLp_two_iff_integrable_sq_norm (circleR_measurable ..).aestronglyMeasurable).mpr
    simp only [Real.norm_eq_abs,sq_abs]
    exact m.integrable
  intro T t ht
  have k := spectrum_cut xp th.le (circleR_measurable ..) (circleR_periodic X G B σ)
    lm (circleR_nonneg X G B σ) ((minor_dc m.scale.le θ G B σ).trans dc)
    (fun S hs => mid G B σ ρ S hs m.square m.integrable) far (log X^P) t
  have j := m.compare t ht
  unfold RemainingForm at j
  linarith only [k,b,c,j,rpow_le_rpow_of_exponent_le lg (show -G-8 ≤ -G by linarith)]

/-- For every fixed θ, the only hypothesis after parameter selection
    in this route to (2) is a pointwise bound at |k| > X^40. -/
theorem minor_target (gp : 0 ≤ G) (th : θ < 1/2) :
    ∃ B ν σ P₀ : ℝ, 0 < B ∧ max θ (2/5) < ν ∧ ν < 1/2 ∧ 0 < σ ∧ 4*G < P₀ ∧
    ∀ P : ℝ, P₀ ≤ P →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, MinorReduction X θ G B σ P ((ν+θ)/2) ε) ∧
      (CircleTail G B σ → MinorGoal θ G P) := by
  obtain ⟨B,ν,σ,P₀,b,n,v,g,s,p,r⟩ := improvedMinor gp th
  refine ⟨B,ν,σ,P₀,b,n,v,s,p,fun P hp => ⟨r P hp,?_⟩⟩
  let ε := ((ν+θ)/2-θ)/4
  have ep : 0 < ε := by unfold ε; linarith
  exact minor_of_decay th ep (by unfold ε; linarith) (r P hp ε ep)


end
end GoldbachReview
