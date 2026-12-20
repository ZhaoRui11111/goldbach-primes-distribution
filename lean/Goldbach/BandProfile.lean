import BandWindow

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

lemma band_profile_eq (w : ℝ → ℂ) (X W r : ℝ) (j : ℤ) :
    arcProfile w bandWindow X W r j =
      fun t => bandWindow t * bandMoment (logTest w X W) j (r*(W/X)) 0 t := by
  funext t
  by_cases h : bandWindow t = 0
  · simp [arcProfile,h]
  have u := bandWindow_support h
  have d := _root_.abs_le.mp (band_slide_small (t:=t)
    ⟨by linarith [u.1],by linarith [u.2]⟩)
  rw [arcProfile,← integral_sub_right_eq_self _ (2:ℝ),bandMoment,bandIntegral,arcOsc,
    intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 4),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine congrArg (fun z : ℂ => bandWindow t * z) ?_
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [bandShift,iteratedDeriv_zero,bandWave,arcPhase,arcShape,e_add,Int.cast_neg,mul_assoc,
      bandSlide,neg_div,sub_eq_add_neg]
  · intro x hx
    rw [bandShift,iteratedDeriv_zero,logTest_support,zero_mul]
    rw [Set.mem_Ioc] at hx
    by_contra! h
    have z := _root_.abs_lt.mp h
    exact hx ⟨by linarith,by linarith⟩

theorem prime_band_profile :
    ∃ D : ℝ, 0 < D ∧ ∀ {X W η F r : ℝ} {j : ℤ},
      0 < X → 0 < W → η*X ≤ 1024*W → W ≤ 3072*X → 0 < η → η ≤ 1 → 0 < F → F ≤ |r| →
      Nonempty (Smooth3 (arcProfile (primeCutoff η) bandWindow X W r j) ((D/η^5)/√F)) := by
  obtain ⟨C,cp,⟨p⟩⟩ := bandWindow_smooth
  obtain ⟨E,ep,t⟩ := band_log_bound
  have := bandFactor_pos
  refine ⟨8*C*(8*(4*E*bandFactor)),by positivity,?_⟩
  intro X W η F r j xp wp lw wu hp hu fp fr
  have z := @t X W η xp wp wu hp hu
  have m := band_triple
    (M:=bandMoment (logTest (primeCutoff η) X W) j (r*(W/X)))
    (fun h => band_moment_weight (logTest_smooth (primeCutoff_smooth _) _ _) (@z) _ _ h)
    (fun h _ ht => band_moment_bound (primeCutoff_smooth _) z j fp hp hu (band_rate xp wp lw fp fr) h ht)
  rw [band_profile_eq,show (8*C*(8*(4*E*bandFactor))/η^5)/√F =
    8*C*(8*(4*(E/η^4)*(bandFactor/η)/√F)) by ring]
  exact ⟨p.bandMul m.some⟩

end
end GoldbachReview
