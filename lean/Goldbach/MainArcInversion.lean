import MainArcBox

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

open scoped FourierTransform Convolution


lemma mainArcFourier_eq (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = ∫ y, e (-w*y) * f y := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul,e]
  congr 2
  push_cast
  ring

lemma mainArcBox_fourier (hX : 0 < X) (t w : ℝ) :
    𝓕 (mainArcBox X t) w = mainArcWave X (-w+t) := by
  rw [mainArcFourier_eq,mainArcWave,intervalIntegral.integral_of_le (by positivity),
    ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [mainArcBox, Set.indicator,add_mul,e_add]
  split <;> simp

lemma mainArcConvolution_fourier (hX : 0 < X) (t w : ℝ) :
    𝓕 (mainArcConvolution X t) w = mainArcWave X (-w+t) * mainArcWave X (-w) := by
  rw [mainArcConvolution, Real.fourier_mul_convolution_eq (mainArcBox_integrable X t)
    (mainArcBox_integrable X 0),mainArcBox_fourier hX,mainArcBox_fourier hX,add_zero]

lemma mainArcKernel_integrable (hX : 0 < X) (t : ℝ) (N : ℕ) :
    Integrable (mainArcKernel X t N) := by
  have h : |t| ≤ ((1+|t|)*(2*X))/(2*X) := by
    rw [mul_div_cancel_right₀ _ (by positivity)]
    linarith
  exact (mainArcIntegral_tail hX (by positivity) h N).1

lemma mainArcConvolution_fourier_integrable (hX : 0 < X) (t : ℝ) :
    Integrable (𝓕 (mainArcConvolution X t)) := by
  have he : e 0 = 1 := by simp [e]
  have eq : 𝓕 (mainArcConvolution X t) = fun w => mainArcKernel X t 0 (-w) := by
    funext w
    rw [mainArcConvolution_fourier hX,mainArcKernel]
    simp [he]
  rw [eq]
  exact (mainArcKernel_integrable hX t 0).comp_neg


/-- Invert the convolution of a modulated box and a constant box at the
    actual row N. There is no sign change left on the modulation. -/
theorem mainArcLine_eq (hX : 0 < X) (hN : (N:ℝ) ≤ 2*X) (t : ℝ) :
    mainArcLine X t N = mainArcSegment N t := by
  rw [← mainArcConvolution_segment hN,
    ← (mainArcConvolution_integrable X t).fourierInv_fourier_eq
      (mainArcConvolution_fourier_integrable hX t)
      (mainArcConvolution_continuous X t).continuousAt,
    Real.fourierInv_eq_fourier_neg,mainArcFourier_eq,mainArcLine,
    ← integral_neg_eq_self (mainArcKernel X t N) volume]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [mainArcKernel,mainArcConvolution_fourier hX,neg_neg,neg_mul_neg]
  ring

end GoldbachReview
end
