import MajorAbel

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.PrimeDistribution

variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}


lemma major_unit_prefix (yp : 0 ≤ y) (yx : y ≤ 2*X) (hq : 1 ≤ q) (ha : a.Coprime q) :
    ‖(psiAP y q a:ℂ) - majorDensity q a*y‖ ≤ majorDelta X q := by
  have m := major_prefix_closed yp yx hq ha
  rw [majorDensity,ite_eq_left ha,inv_mul_eq_div]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact m

lemma major_unit_identity (xp : 0 ≤ x) (β : ℝ) (q a : ℕ) :
    majorColumn x β q a - majorModel x β q a =
      ((psiAP x q a:ℂ) - majorDensity q a*x)*majorWave β x -
      ∫ t in (0:ℝ)..x, ((psiAP t q a:ℂ)-majorDensity q a*t)*deriv (majorWave β) t := by
  have u := major_abel xp β q a
  have v : majorModel x β q a = _ := major_continuous_abel x β (majorDensity q a)
  have k : Continuous (fun t : ℝ => majorDensity q a*(t:ℂ)*deriv (majorWave β) t) :=
    (continuous_const.mul Complex.continuous_ofReal).mul (major_wave_deriv_cont β)
  rw [u,v]
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (major_prefix_int xp β q a) (k.intervalIntegrable _ _)]
  ring

theorem major_unit_column (xp : 0 < X) (hq : 1 ≤ q) (ha : a.Coprime q) (β : ℝ) :
    ‖majorColumn (2*X) β q a - majorModel (2*X) β q a‖ ≤
      (1+4*π*X*|β|)*majorDelta X q := by
  have p : 0 ≤ 2*X := by positivity
  rw [major_unit_identity p]
  refine (norm_sub_le ..).trans ?_
  have u : ∀ t ∈ Set.uIoc 0 (2*X),
      ‖((psiAP t q a:ℂ)-majorDensity q a*t)*deriv (majorWave β) t‖ ≤
      majorDelta X q*(2*π*|β|) := by
    rw [Set.uIoc_of_le p]
    intro t ht
    rw [norm_mul,major_wave_deriv_norm]
    exact mul_le_mul_of_nonneg_right (major_unit_prefix ht.1.le ht.2 hq ha) (by positivity)
  have v := intervalIntegral.norm_integral_le_of_norm_le_const u
  rw [sub_zero,abs_of_nonneg p] at v
  rw [norm_mul,majorWave,norm_e,mul_one]
  refine (add_le_add (major_unit_prefix p le_rfl hq ha) v).trans_eq ?_
  ring

def majorCost (X T : ℝ) (m : ℕ) := (1+8*π*T)*majorDelta X m + log (2*X)

/-- Uniform one-column replacement on both beta and beta+t,
    including non-unit residue classes. -/
theorem major_column_bound (x1 : 1 ≤ X) (hq : 1 ≤ q) (a : ℕ)
    (offset : |β| ≤ 2*T/X) :
    ‖majorColumn (2*X) β q a - majorModel (2*X) β q a‖ ≤ majorCost X T q := by
  have xp : 0 < X := by linarith
  have m := (le_div_iff₀ xp).mp offset
  have tp : 0 ≤ T := by nlinarith [abs_nonneg β]
  have dp : 0 ≤ majorDelta X q := major_delta_nonneg (by positivity) hq
  unfold majorCost
  by_cases ha : a.Coprime q
  · refine (major_unit_column xp hq ha β).trans (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right ?_ dp) (log_nonneg (by linarith)))
    linarith [mul_le_mul_of_nonneg_left m pi_pos.le]
  · exact (major_column_nonunit (by linarith) ha β).trans (le_add_of_nonneg_left (by positivity))

end GoldbachReview
end
