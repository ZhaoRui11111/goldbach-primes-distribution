import GaussDecomposition

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

namespace GoldbachReview

open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open MeasureTheory

variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X G : ℝ}

def primeWidth (X G : ℝ) := log X ^ (-(2*G+40))

lemma primeWidth_bounds (g : 0 ≤ G) :
    ∀ᶠ X : ℝ in atTop, 0 < primeWidth X G ∧ primeWidth X G ≤ 1 ∧ 1/X ≤ primeWidth X G := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop (2*G+40) (by norm_num : (0:ℝ)<1)).bound zero_lt_one]
    with X xp l b
  have p : 0 < X := by linarith
  have t : 1 ≤ log X^(2*G+40) := one_le_rpow l (by linarith)
  rw [Real.norm_eq_abs,abs_of_pos (by linarith : 0 < log X^(2*G+40)),rpow_one,one_mul,
    Real.norm_eq_abs,abs_of_pos p] at b
  rw [primeWidth,rpow_neg (log_pos xp).le]
  exact ⟨by positivity,inv_le_one_of_one_le₀ t,one_div_le_one_div_of_le
    (by linarith) b |>.trans_eq (one_div _ )⟩

theorem smoothing_log_error (g : 0 ≤ G) :
    ∀ᶠ X : ℝ in atTop,
      X * (∫ x in (0:ℝ)..1,
        ‖primeWave X x - smoothMangoldt (primeCutoff (primeWidth X G)) X x‖^2)
      ≤ log X ^ (-G-10) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 16),
    primeWidth_bounds g] with X xp l w
  have p : 0 < X := by linarith
  have lg := log_pos xp
  have u : log (2*X) ≤ 2*log X := by
    rw [log_mul (by norm_num) p.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine (prime_smoothing_error xp.le w.1 w.2.1).trans ?_
  calc
    _ ≤ 4 * primeWidth X G * (2*log X)^2 := by
      exact mul_le_mul (by linarith [w.2.2])
        (pow_le_pow_left₀ (log_nonneg (by linarith)) u _) (sq_nonneg _)
        (mul_nonneg (by norm_num) w.1.le)
    _ = 16 * log X^(-(2*G+40)+2) := by rw [primeWidth,rpow_add lg,rpow_two]; ring
    _ ≤ log X * log X^(-(2*G+40)+2) := mul_le_mul_of_nonneg_right l (by positivity)
    _ = log X^(-(2*G+40)+2+1) := by rw [rpow_add lg _ 1,rpow_one,mul_comm]
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

theorem nonunit_log_error (G : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      X * (8*(1+log X)^2 * X^(-3/4:ℝ))^2 ≤ log X ^ (-G-10) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop (G+14) (by norm_num : (0:ℝ)<1/2)).bound
      (by norm_num : (0:ℝ)<1/1024)] with X xp l b
  have p : 0 < X := by linarith
  have lg := log_pos xp
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < log X^(G+14)),
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < X^(1/2:ℝ))] at b
  have h : X*(X^(-3/4:ℝ))^2 = (X^(1/2:ℝ))⁻¹ := by
    rw [← rpow_mul_natCast p.le,← rpow_neg p.le,show X * X^((-3/4:ℝ)*(↑(2:ℕ):ℝ)) =
      X^((-3/4:ℝ)*(↑(2:ℕ):ℝ)+1) by rw [rpow_add p,rpow_one,mul_comm]]
    norm_num
  calc
    _ ≤ X * (8*(2*log X)^2 * X^(-3/4:ℝ))^2 := by
      gcongr
      linarith
    _ = 1024 * log X^4 * (X^(1/2:ℝ))⁻¹ := by rw [← h]; ring
    _ ≤ _ := by
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),show (-G-10:ℝ) = -(G+10) by ring,
        rpow_neg lg.le,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_assoc,
        ← rpow_natCast (log X) 4,← rpow_add lg,show ((4:ℕ):ℝ)+(G+10) = G+14 by push_cast; ring]
      linarith

def gaussFront (X η x : ℝ) :=
  ‖primeWave X x - smoothMangoldt (primeCutoff η) X x‖ + 8*(1+log X)^2 * X^(-3/4:ℝ)

lemma smooth_delta_continuous (X η : ℝ) :
    Continuous fun x => ‖primeWave X x - smoothMangoldt (primeCutoff η) X x‖ := by
  simp_rw [primeWave_eq,smoothMangoldt]
  unfold e
  fun_prop

theorem gauss_front_integral (g : 0 ≤ G) :
    ∀ᶠ X : ℝ in atTop, X * (∫ x in (0:ℝ)..1, gaussFront X (primeWidth X G) x ^ 2) ≤
      4 * log X ^ (-G-10) := by
  filter_upwards [eventually_gt_atTop 1,smoothing_log_error g,nonunit_log_error G]
    with X xp sm nu
  let η := primeWidth X G
  let d := fun x => ‖primeWave X x - smoothMangoldt (primeCutoff η) X x‖
  let u := 8*(1+log X)^2 * X^(-3/4:ℝ)
  have hc : Continuous d := smooth_delta_continuous _ _
  have h : (∫ x in (0:ℝ)..1, (d x + u)^2) ≤ ∫ x in (0:ℝ)..1, 2*(d x)^2 + 2*u^2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((show Continuous (fun x => (d x+u)^2) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x => 2*(d x)^2+2*u^2) by fun_prop).intervalIntegrable _ _) ?_
    exact fun x _ => by nlinarith [sq_nonneg (d x-u)]
  rw [intervalIntegral.integral_add
    ((show Continuous (fun x => 2*(d x)^2) by fun_prop).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    sub_zero,one_smul] at h
  refine (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ X)).trans ?_
  change X * (∫ x in (0:ℝ)..1, d x ^ 2) ≤ _ at sm
  change X * u^2 ≤ _ at nu
  linarith

end
end GoldbachReview
