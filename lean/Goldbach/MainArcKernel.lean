import MainArcFourier

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}


open LixiangAnalyticNumberTheory.AnalyticTools.Summation

theorem mainArcWave_bound (X : ℝ) {β : ℝ} (hb : β ≠ 0) :
    ‖mainArcWave X β‖ ≤ 1 / |β| := by
  have he := intervalIntegral.integral_deriv_eq_sub (a:=(0:ℝ)) (b:=2*X)
    (f:=majorWave β) (fun x _ => (hasDerivAt_e_mul β x).differentiableAt)
    ((major_wave_deriv_cont β).intervalIntegrable _ _)
  simp only [major_wave_deriv,intervalIntegral.integral_const_mul] at he
  have h := (congrArg norm he).trans_le (norm_sub_le _ _)
  simp only [majorWave,norm_mul,norm_e,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,abs_of_pos pi_pos] at h
  rw [le_div_iff₀ (abs_pos.mpr hb),mainArcWave]
  nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
    (mul_nonneg (abs_nonneg β) (norm_nonneg (∫ y in (0:ℝ)..2*X, e (β*y))))]

lemma mainArcKernel_bound (X : ℝ) (N : ℕ) {β t : ℝ} (hb : 0 < |β|) (ht : |t| ≤ |β|/2) :
    ‖mainArcKernel X t N β‖ ≤ 2 * (|β|:ℝ)^(-(2:ℝ)) := by
  have hu : |β|/2 ≤ |β+t| := by
    have h := abs_add_le (β+t) (-t)
    rw [add_neg_cancel_right,abs_neg] at h
    linarith
  have hv : 0 < |β+t| := by linarith
  rw [mainArcKernel,norm_mul,norm_e,mul_one,norm_mul,Real.rpow_neg hb.le, Real.rpow_two]
  refine (mul_le_mul (mainArcWave_bound X (abs_pos.mp hv))
    (mainArcWave_bound X (abs_pos.mp hb)) (norm_nonneg _) (by positivity)).trans ?_
  field_simp
  linarith

lemma mainArcKernel_side (X : ℝ) (N : ℕ) {R t : ℝ} (hR : 0 < R) (ht : |t| ≤ R/2)
    (g : ℝ → ℝ) (hc : Continuous g) (hg : ∀ x, |g x| = |x|) :
    IntegrableOn (fun x => mainArcKernel X t N (g x)) (Set.Ioi R) ∧
    ‖∫ x in Set.Ioi R, mainArcKernel X t N (g x)‖ ≤ 2 / R := by
  have he : (-(2:ℝ)) < -1 := by norm_num
  have hs : Integrable (fun x => 2 * x^(-(2:ℝ))) (volume.restrict (Set.Ioi R)) :=
    (integrableOn_Ioi_rpow_of_lt he hR).const_mul 2
  have hb : ∀ᵐ x ∂volume.restrict (Set.Ioi R), ‖mainArcKernel X t N (g x)‖ ≤ 2*x^(-(2:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hu : R < x := hx
    have e : |g x| = x := (hg x).trans (abs_of_pos (hR.trans hu))
    exact (mainArcKernel_bound X N (β:=g x) (by linarith) (by linarith : |t| ≤ |g x|/2)).trans_eq
      (by rw [e])
  refine ⟨hs.mono' ((mainArcKernel_continuous X t N).comp hc).aestronglyMeasurable hb,?_⟩
  refine (norm_integral_le_of_norm_le hs hb).trans_eq ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt he hR,
    show -(2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one]
  ring

end GoldbachReview
end
