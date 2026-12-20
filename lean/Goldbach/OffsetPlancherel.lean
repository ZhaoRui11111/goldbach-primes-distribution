import LogTransport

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


variable {g : ℝ → ℂ}

lemma integral_wave (g : ℝ → ℂ) (t : ℝ) :
    𝓕 g t = ∫ y : ℝ, e (-(y*t)) * g y := by
  rw [fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,e]
  push_cast
  refine congrArg (fun a : ℂ => Complex.exp a * g y) ?_
  ring

lemma transform_positive (g : ℝ → ℂ) (a t : ℝ) :
    𝓕 (onPositive g) (-a*t) =
      ∫ y : ℝ, g y * e (t*(a*exp (32*y))) := by
  rw [integral_wave,exp_subst]
  · apply integral_congr_ae
    filter_upwards with y
    rw [onPositive_exp,Complex.real_smul,show -(exp (32*y)*(-a*t)) = t*(a*exp (32*y)) by ring]
    push_cast
    have h : (exp (32*y):ℂ) ≠ 0 := by exact_mod_cast (exp_pos (32*y)).ne'
    field_simp
  · intro y hy
    rw [onPositive,ite_eq_right (not_lt.mpr hy),mul_zero]

lemma density_mass (g : ℝ → ℂ) :
    (∫ v : ℝ, ‖onPositive g v‖^2) =
    ∫ y : ℝ, ‖g y‖^2/(32*exp (32*y)) := by
  rw [exp_subst]
  · apply integral_congr_ae
    filter_upwards with y
    rw [onPositive_exp,smul_eq_mul,norm_div,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le]
    norm_num
    have h := exp_pos (32*y)
    field_simp
  · intro y hy
    rw [onPositive,ite_eq_right (not_lt.mpr hy),norm_zero]
    norm_num

theorem offset_parseval (hg : ContDiff ℝ ∞ g) (u : halfPeriod g) {a : ℝ} (ap : 0 < a) :
    (∫ t : ℝ, ‖∫ y : ℝ, g y * e (t*(a*exp (32*y)))‖^2) =
      a⁻¹ * ∫ y : ℝ, ‖g y‖^2/(32*exp (32*y)) := by
  let H := transportMap hg u
  simp_rw [← transform_positive]
  change (∫ t : ℝ, ‖𝓕 H (-a*t)‖^2) = _
  rw [Measure.integral_comp_mul_left (fun t => ‖𝓕 H t‖^2) (-a),smul_eq_mul,
    SchwartzMap.integral_norm_sq_fourier,abs_inv,abs_neg,abs_of_pos ap]
  exact congrArg (a⁻¹ * ·) (density_mass g)

end
end GoldbachReview
