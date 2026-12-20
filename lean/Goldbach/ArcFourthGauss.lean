import ArcFourthScale
import GaussSources

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open Real
variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}


open LixiangAnalyticNumberTheory.DirichletLFunctions

def arcGaussWeights (q : ℕ) [NeZero q] (z : Sample f) :=
  shiftedGaussSum (arcChar q (toSource z).1)⁻¹ 1

/-- The contribution for one conductor and one layer, over all numerators.
    Nonunits have zero contribution. -/
def arcResponse (q : ℕ) [NeZero q] (W : Finset (Sample f)) (b : Sample f → ℂ)
    (K : ℤ → ℝ → ℂ) (x : ZMod q) (t : ℝ) :=
  ∑ z ∈ W, arcFactor q x.val (toSource z).1 * b z * K z.2 t

variable [NeZero q]

lemma arcResponse_vanish (W : Finset (Sample f)) (b : Sample f → ℂ)
    {x : ZMod q} (h : ¬ IsUnit x) (t : ℝ) :
    arcResponse q W b K x t = 0 := by
  refine sum_eq_zero fun z _ => ?_
  rw [arcFactor,ZMod.natCast_zmod_val,MulChar.map_nonunit _ h]
  simp

lemma arcWave_response (d : f ∣ q) (W : Finset (Sample f))
    (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ) (c : Cutoff) (X : ℝ)
    (x : ZMod q) (t : ℝ) :
    arcResponse q W (boxCoeff s k a c X) K x t =
    arcWave d W (arcCharge s k a c X q (arcGaussWeights q)) K x t := by
  refine sum_congr rfl fun z _ => ?_
  have e : arcChar q (toSource z).1 = arcLift d z := arcChar_eq (s:=(toSource z).1) d
  rw [arcCharge,arcGaussWeights,arcFactor,ZMod.natCast_zmod_val,e]
  ring

variable [NeZero f]

def arcLayerIntegral (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (f q : ℕ) [NeZero f] [NeZero q] (J : ℕ) (X : ℝ)
    (u : Indices s) (K : ℤ → ℝ → ℂ) (μ : Measure ℝ) :=
  ∫ t, ∑ x : ZMod q, ‖arcResponse q (sampleLayer f J s k a hc X u)
    (boxCoeff s k a c X) K x t‖^4 ∂μ

set_option maxRecDepth 4000 in
theorem BoxOutcome.arc22 (r : BoxOutcome f J s k a hc X (f*F) δ θ ν σ A)
    (xp : 0 < X) (fp : 0 < F) (d : f ∣ q) (left : u ∈ leftKeys s k X (f*F) σ)
    (h : ArcKernel (sampleLayer f J s k a hc X u) K μ (H/F)) :
    arcLayerIntegral s k a hc f q J X u K μ ≤
    ((q:ℝ)/q.totient)^3 * ((f:ℝ)/q)^3 * (1024^4*heightCost*H) *
      remainderCost s k a hc f J X F σ u := by
  have cap : ∀ z ∈ sampleLayer f J s k a hc X u, ‖arcGaussWeights q z‖ ≤ √f := by
    intro z hz
    have m := (mem_filter.mp (mem_filter.mp hz).1).1
    have p := (significant_iff.mp m).2.1
    have t : (toSource z).1 ∈ arcSources q := arcSources_mem.mpr ⟨d,p⟩
    exact arcGauss_bound t
  simp only [arcLayerIntegral,arcWave_response d]
  exact r.arc_layer xp fp d left h cap

end
end GoldbachReview
