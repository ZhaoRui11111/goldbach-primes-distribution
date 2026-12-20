import FejerLocal

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

def fejerCoeff (X : ℝ) (R : ℕ) (a b : ℝ) (j : ℤ) : ℂ :=
  ((fejerTint R j:ℂ) * (∫ y in Set.Icc a b, e (-(j:ℝ)/(4*X)*y))) / ((4*X:ℝ):ℂ)

lemma fejer_interval_wave {β : ℝ} (ab : a ≤ b) (nz : β ≠ 0) :
    ‖∫ y in Set.Icc a b, e (β*y)‖ ≤ 1 / |β| := by
  have t := intervalIntegral.integral_comp_add_right (fun y : ℝ => e (β*y))
    (a:=0) (b:=b-a) a
  rw [zero_add,sub_add_cancel] at t
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ab,← t]
  simp only [mul_add,e_add]
  rw [intervalIntegral.integral_mul_const,norm_mul,norm_e,mul_one]
  have h := mainArcWave_bound ((b-a)/2) nz
  rwa [mainArcWave,show 2*((b-a)/2) = b-a by ring] at h

theorem fejerCoeff_bound (xp : 0 < X) (ap : 0 ≤ a) (ab : a ≤ b) (bu : b ≤ 2*X)
    (R : ℕ) (j : ℤ) : ‖fejerCoeff X R a b j‖ ≤ 2/(1+|(j:ℝ)|) := by
  have lp : 0 < 4*X := by positivity
  have m : ‖(fejerTint R j:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (fejerTint_bound R j).1]
    exact (fejerTint_bound R j).2
  have r : ‖((4*X:ℝ):ℂ)‖ = 4*X := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos lp]
  rw [fejerCoeff,norm_div,norm_mul,r]
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) m) lp.le).trans ?_
  by_cases e₀ : j = 0
  · subst j
    simp [e,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ab)]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab)]
    field_simp
    linarith
  have p : 1 ≤ |(j:ℝ)| := by exact_mod_cast (show 1 ≤ |j| from abs_pos.mpr e₀)
  have n : (j:ℝ) ≠ 0 := by exact_mod_cast e₀
  have v := fejer_interval_wave ab (div_ne_zero (neg_ne_zero.mpr n) lp.ne')
  refine (div_le_div_of_nonneg_right v lp.le).trans ?_
  rw [abs_div,abs_neg,abs_of_pos lp]
  field_simp
  linarith

end
end GoldbachReview
