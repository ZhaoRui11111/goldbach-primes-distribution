import GridShiftImage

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

variable {θ : ℝ}

lemma gridCost_nonnegative (xp : 0 < X) (T Q : ℝ) : 0 ≤ gridCost X T Q := by
  unfold gridCost
  positivity

lemma grid_scale (xp : 1 ≤ X) (th : θ ≤ 1/2) : (X^θ)^2 ≤ X := by
  rw [← rpow_mul_natCast (zero_le_one.trans xp)]
  exact rpow_le_self_of_one_le xp (by push_cast; linarith)

theorem gridCost_asymptotic (th : θ < 1/2) (P : ℝ) :
    ∀ᶠ X : ℝ in atTop, gridCost X (log X^P) (X^θ) ≤ 5*log X^(-P/2) := by
  have e : 0 < 1-2*θ := by linarith
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop (2+P/2) e).bound (by norm_num : (0:ℝ)<1/16)]
      with X xp l h
  have p := log_pos xp
  have t := zero_lt_one.trans xp
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos p _),
    abs_of_pos (rpow_pos_of_pos t _)] at h
  rw [rpow_add p, rpow_two] at h
  have a : 4/√(log X^P) = 4*log X^(-P/2) := by
    rw [sqrt_eq_rpow,← rpow_mul p.le,show P * (1/2:ℝ) = P/2 by ring,
      neg_div,rpow_neg p.le,div_eq_mul_inv]
  have b : 4*(1+log X)^2*(X^θ)^2/X ≤ log X^(-P/2) := by
    rw [neg_div,rpow_neg p.le,← one_div,div_le_div_iff₀ t (by positivity),one_mul]
    calc
      _ ≤ 4*(2*log X)^2*(X^θ)^2*log X^(P/2) := by gcongr; linarith
      _ = 16*(log X^2*log X^(P/2))*(X^θ)^2 := by ring
      _ ≤ 16*(1/16*X^(1-2*θ))*(X^θ)^2 := by gcongr
      _ = X := by
        rw [← rpow_mul_natCast t.le,show 16*(1/16*X^(1-2*θ)) = X^(1-2*θ) by ring,
          ← rpow_add t,show 1-2*θ+θ*(↑(2:ℕ):ℝ) = 1 by push_cast; ring,rpow_one]
  rw [gridCost,a]
  linarith

end
end GoldbachReview
