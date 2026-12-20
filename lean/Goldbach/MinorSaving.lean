import MinorSpectrum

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

lemma log_against_power (G : ℝ) {r : ℝ} (h : r < 0) :
    ∀ᶠ X : ℝ in atTop, X^r ≤ log X^(-G) := by
  filter_upwards [eventually_gt_atTop 1,shift_log_absorb G (neg_pos.mpr h)] with X x m
  have a := zero_lt_one.trans x
  rw [rpow_neg a.le] at m
  rw [rpow_neg (log_pos x).le]
  have l := log_pos x
  exact (le_inv_comm₀ (by positivity) (by positivity)).mpr m

lemma minor_dc_log (th : θ < 1/2) (G : ℝ) :
    ∀ᶠ X : ℝ in atTop, 64*log (2*X)^4 * X^(2*θ-1) ≤ 64*log X^(-G) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    log_against_power (G+8) (by linarith : 2*θ-1 < 0)] with X x l b
  have lp := log_pos x
  have y : log (2*X) ≤ log X^2 := by
    rw [log_mul (by norm_num) (by linarith)]
    nlinarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have w : log (2*X)^4 ≤ log X^(8:ℝ) := by
    rw [show log X^(8:ℝ) = (log X^2)^4 by rw [← pow_mul]; norm_cast]
    exact pow_le_pow_left₀ (log_nonneg (by linarith)) y _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 64))
    b (by have := zero_lt_one.trans x; positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc,← rpow_add lp,show (8:ℝ) + -(G+8) = -G by ring]


end
end GoldbachReview
