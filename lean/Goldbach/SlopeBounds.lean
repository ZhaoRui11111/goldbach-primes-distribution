import Dilation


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

def kappa (j : ℤ) : ℂ := ((2*π/32*j:ℝ):ℂ)*Complex.I
def slopeOne (j : ℤ) (x : ℝ) := kappa j * (↑(-(x⁻¹)^2:ℝ):ℂ)
def slopeTwo (j : ℤ) (x : ℝ) := kappa j * (↑(2*(x⁻¹)^3:ℝ):ℂ)

lemma slope_formula (j : ℤ) : logSlope j = fun x : ℝ => kappa j * (↑(x⁻¹):ℂ) := by
  funext x
  unfold logSlope argD kappa
  push_cast
  ring

lemma height_one (j : ℤ) : 1 ≤ (hScale j:ℝ) := by
  exact_mod_cast Nat.one_le_pow (hLevel j) 2 (by decide)

lemma kappa_bound (j : ℤ) : ‖kappa j‖ ≤ (hScale j:ℝ) := by
  have b : j.natAbs ≤ 2*hScale j := (le_max_right 1 j.natAbs).trans (hScale_range j).2.le
  have c : (j.natAbs:ℝ) ≤ 2*(hScale j:ℝ) := by exact_mod_cast b
  have t : |(j:ℝ)| ≤ 2*(hScale j:ℝ) := by simpa using c
  rw [kappa,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<2*π/32)]
  nlinarith [pi_lt_four,abs_nonneg (j:ℝ),height_one j]

lemma slope_one (j : ℤ) {x : ℝ} (hx : x ∈ compactRange) :
    HasDerivAt (logSlope j) (slopeOne j x) x := by
  rw [slope_formula,slopeOne]
  have h := (hasDerivAt_id' x).inv (range_pos hx).ne'
  convert h.ofReal_comp.const_mul (kappa j) using 1
  push_cast
  ring

lemma slope_two (j : ℤ) {x : ℝ} (hx : x ∈ compactRange) :
    HasDerivAt (slopeOne j) (slopeTwo j x) x := by
  have h := (((hasDerivAt_id' x).inv (range_pos hx).ne').pow 2).neg
  convert h.ofReal_comp.const_mul (kappa j) using 1
  · rfl
  unfold slopeTwo
  simp only [Pi.inv_apply,Nat.reduceSub,pow_one]
  push_cast
  ring

lemma slope_cont (j : ℤ) : ContinuousOn (slopeTwo j) compactRange := by
  unfold slopeTwo
  apply continuousOn_const.mul
  apply Complex.continuous_ofReal.comp_continuousOn
  exact continuousOn_const.mul ((continuousOn_id.inv₀ (fun x hx => (range_pos hx).ne')).pow 3)

theorem slope_bounds (j : ℤ) {x : ℝ} (hx : x ∈ compactRange) :
    ‖logSlope j x‖ ≤ 16*(hScale j:ℝ) ∧ ‖slopeOne j x‖ ≤ 16*(hScale j:ℝ) ∧
    ‖slopeTwo j x‖ ≤ 16*(hScale j:ℝ) := by
  have p := range_pos hx
  have u : x⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ p]; linarith [hx.1]
  have upper (y : ℝ) (h : |y| ≤ 16) :
      ‖kappa j * (y:ℂ)‖ ≤ 16*(hScale j:ℝ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm (16:ℝ)]
    exact mul_le_mul (kappa_bound j) h (abs_nonneg _) (by positivity)
  rw [slope_formula,slopeOne,slopeTwo]
  refine ⟨upper _ ?_,upper _ ?_,upper _ ?_⟩
  · rw [abs_of_pos (by positivity)]; linarith
  · rw [abs_neg,abs_of_pos (by positivity)]
    linarith [pow_le_pow_left₀ (inv_pos.mpr p).le u 2]
  · rw [abs_of_pos (by positivity)]
    linarith [pow_le_pow_left₀ (inv_pos.mpr p).le u 3]

end
end GoldbachReview
