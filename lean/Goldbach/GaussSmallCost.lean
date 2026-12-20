import GaussSmallMap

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

variable {X B G : ℝ}

lemma foldCost_log : LogBound foldCost := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  exact (LogBound.const (by norm_num : (0:ℝ) ≤ 1024)).mul
    (((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l).pow 10)

def tinyNumerator (X G B : ℝ) :=
  8*(1+log X) * (foldCost X ^ 2 *
    (12*(1024*log X^(2*G+40))*exp 16*(1+log X)^2 * (6*log X^B)))

lemma tinyNumerator_log (gp : 0 ≤ G) (bp : 0 ≤ B) :
    LogBound (fun X => tinyNumerator X G B) := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have a := (LogBound.const (by norm_num : (0:ℝ) ≤ 1024)).mul
    (LogBound.lg.rpow (by positivity : 0 ≤ 2*G+40))
  have b := (((LogBound.const (by norm_num : (0:ℝ) ≤ 12)).mul a).mul
    (LogBound.const (exp_pos 16).le)).mul (l.pow 2)
  have e := (LogBound.const (by norm_num : (0:ℝ) ≤ 6)).mul (LogBound.lg.rpow bp)
  exact ((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l).mul
    ((foldCost_log.pow 2).mul (b.mul e))

lemma tinyCost_eventually (gp : 0 ≤ G) (bp : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop,
      ((range (depth X+1)).card:ℝ) * (foldCost X^2 * tinyCost X (primeWidth X G) B) ≤
        log X ^ (-G-10) := by
  obtain ⟨C,_,h⟩ := tinyNumerator_log gp bp
  filter_upwards [h,eventually_gt_atTop 1,primeWidth_bounds gp,
    (isLittleO_log_rpow_rpow_atTop (C+(G+10)) (by norm_num : (0:ℝ)<3)).bound zero_lt_one]
    with X m xp w b
  have x : 0 < X := by linarith
  have l := log_pos xp
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < log X^(C+(G+10))),one_mul,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < X^(3:ℝ)),
    rpow_add l,show X ^ (3:ℝ) = X^3 by norm_cast] at b
  rw [card_range,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (depth_bound xp)
    (mul_nonneg (sq_nonneg _) (tinyCost_pos xp w.1 B))).trans ?_
  calc
    _ = tinyNumerator X G B / X^3 := by
      rw [tinyNumerator,tinyCost,primeWidth,rpow_neg l.le,div_inv_eq_mul]
      ring
    _ ≤ log X ^ C / X^3 := div_le_div_of_nonneg_right m.2 (by positivity)
    _ ≤ _ := by
      rw [show (-G-10:ℝ) = -(G+10) by ring,rpow_neg l.le,← one_div,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact b

end
end GoldbachReview
