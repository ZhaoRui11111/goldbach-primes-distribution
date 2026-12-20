import ActualUnitBand

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.ExponentialSums (vanDerCorput_integral_second_deriv)
variable {η X W F α r D B : ℝ} {j : ℤ} {w a d : ℝ → ℂ}

def bandWave (j : ℤ) (α x : ℝ) := e (arcPhase j α x)

lemma band_cont (j : ℤ) (α : ℝ) : Continuous (bandWave j α) := by
  unfold bandWave e arcPhase arcShape
  fun_prop

lemma band_curvature (fp : 0 < F) (hp : 0 < η) (hu : η ≤ 1)
    (lo : F*η ≤ 1024*|α|) {x : ℝ} (hx : x ∈ compactRange) :
    F*(η^2*exp (-48)) ≤ |2*π*(32*(32*arcShape α x))| := by
  have u : F*η^2 ≤ 1024*|α| :=
    (mul_le_mul_of_nonneg_left (by nlinarith : η^2 ≤ η) fp.le).trans lo
  have m : exp (-48) ≤ exp (32*(x-2)) := exp_le_exp.mpr (by linarith [hx.1])
  have t := mul_le_mul u m (exp_pos _).le (by positivity)
  rw [arcShape,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<32),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<32),abs_mul,abs_of_pos (exp_pos _)]
  exact (show F*(η^2*exp (-48)) ≤ 32*(32*(|α| *exp (32*(x-2)))) by linarith).trans
    (le_mul_of_one_le_left (by positivity) (by linarith [pi_gt_three]))

def bandFactor := 8 / √(exp (-48))

lemma bandFactor_pos : 0 < bandFactor := by unfold bandFactor; positivity

lemma band_prefix (j : ℤ) (fp : 0 < F) (hp : 0 < η) (hu : η ≤ 1)
    (lo : F*η ≤ 1024*|α|) {b : ℝ} (hb : b ∈ compactRange) :
    ‖∫ x in (1/2:ℝ)..b, bandWave j α x‖ ≤ (bandFactor/η)/√F := by
  have t := vanDerCorput_integral_second_deriv hb.1
    (F:=fun x => 2*π*arcPhase j α x)
    (F':=fun x => 2*π*(-(j:ℝ)+32*arcShape α x))
    (F'':=fun x => 2*π*(32*(32*arcShape α x)))
    (show 0 < F*(η^2*exp (-48)) by positivity)
    (fun x _ => (arcPhase_deriv j α x).const_mul _)
    (fun x _ => (((arcShape_deriv α x).const_mul 32).const_add (-(j:ℝ))).const_mul _)
    (by unfold arcShape; fun_prop)
    (fun _ hx => band_curvature fp hp hu lo ⟨hx.1,hx.2.trans hb.2⟩)
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat] at t
  simp only [bandWave,e]
  refine t.trans_eq ?_
  rw [sqrt_mul fp.le,sqrt_mul (sq_nonneg η),sqrt_sq hp.le,bandFactor]
  ring

end
end GoldbachReview
