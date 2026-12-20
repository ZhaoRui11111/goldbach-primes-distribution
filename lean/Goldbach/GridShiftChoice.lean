import GridShiftLog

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



variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

variable {θ G C P : ℝ}

theorem gridCost_power (th : θ < 1/2) (h : 62*(C+G+11) ≤ P) :
    ∀ᶠ X : ℝ in atTop, log X^C * gridCost X (log X^P) (X^θ)^(1/31:ℝ)
      ≤ log X^(-G-10) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 5),
    gridCost_asymptotic th P] with X xp l m
  have lg := log_pos xp
  have p := zero_lt_one.trans xp
  have b : gridCost X (log X^P) (X^θ) ≤ log X^(1 + -P/2) := by
    rw [rpow_add lg,rpow_one]
    exact m.trans (mul_le_mul_of_nonneg_right l (by positivity))
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (gridCost_nonnegative p _ _) b
    (by norm_num : (0:ℝ) ≤ 1/31)) (by positivity : 0 ≤ log X^C)).trans ?_
  rw [← rpow_mul lg.le,← rpow_add lg]
  exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

theorem grid_parameter (th : θ < 1/2) (G C : ℝ) :
    ∃ P : ℝ, 4*G < P ∧ ∀ᶠ X : ℝ in atTop,
      log X^C * gridCost X (log X^P) (X^θ)^(1/31:ℝ) ≤ log X^(-G-10) := by
  refine ⟨max (4*G+1) (62*(C+G+11)),lt_of_lt_of_le (by linarith) (le_max_left _ _),
    gridCost_power th (le_max_right _ _)⟩

end
end GoldbachReview
