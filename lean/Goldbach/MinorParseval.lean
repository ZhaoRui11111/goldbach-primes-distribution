import MinorSpectrum
import Mathlib.Analysis.Fourier.AddCircle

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

lemma minor_parseval (m : MemLp U 2 shiftMeasure) :
    HasSum (fun k => ‖minorCoeff U k‖^2) (∫ x in shiftDomain, U x^2) := by
  have a := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  have b : MemLp (fun x => (U x:ℂ)) 2 shiftMeasure := by
    apply (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable m.aestronglyMeasurable)).mpr
    simpa only [Function.comp_apply,Complex.norm_real] using a
  have h := hasSum_sq_fourierCoeffOn (show (0:ℝ)<1 by norm_num) b
  simp only [sub_zero,inv_one,one_smul,intervalIntegral.integral_of_le zero_le_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  refine h.congr_fun fun k => ?_
  rw [fourierCoeffOn_eq_integral,sub_zero,div_one,one_smul,
    intervalIntegral.integral_of_le zero_le_one,minorCoeff]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [fourier_coe_apply,smul_eq_mul,mul_comm (U x:ℂ)]
  unfold e
  push_cast
  apply congrArg (fun a : ℂ => Complex.exp a * (U x : ℂ))
  ring

lemma minor_coeff_shift (per : Function.Periodic U 1) (t : ℝ) (k : ℤ) :
    minorCoeff (fun x => U (x+t)) k = e (k*t) * minorCoeff U k := by
  let f := fun x => (U x:ℂ) * e (-((k:ℝ)*x))
  have p : Function.Periodic f 1 := by
    intro x
    simp only [f,per x,mul_add,mul_one,neg_add,← Int.cast_neg,e_add_int]
  have h : (∫ x in shiftDomain, f (x+t)) = ∫ x in shiftDomain, f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right,zero_add,add_comm 1 t,
      integral_add_one_eq_of_periodic _ p,intervalIntegral.integral_of_le zero_le_one]
  change _ = _ * (∫ x in shiftDomain, f x)
  rw [← h,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  unfold f
  rw [mul_left_comm,← e_add]
  rw [show (k:ℝ)*t + -((k:ℝ)*(x+t)) = -((k:ℝ)*x) by ring]


end
end GoldbachReview
