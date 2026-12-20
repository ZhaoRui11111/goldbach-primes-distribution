import LogBounds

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
open scoped ArithmeticFunction.zeta


variable {B K : ℝ}

lemma meanLoss_bound : LogBound meanLoss := by
  have t := (LogBound.const zero_le_one).add
    ((LogBound.const (by norm_num : (0:ℝ) ≤ 2)).mul LogBound.lg)
  exact (t.pow 20).mul (t.pow (2^20-1))

lemma boxLoss_bound (bp : 0 ≤ B) : LogBound (fun X => boxLoss X B) := by
  have a := LogBound.const (by norm_num : (0:ℝ) ≤ 8388608)
  have b := (LogBound.const (by norm_num : (0:ℝ) ≤ 2)).mul (LogBound.lg.rpow bp)
  exact (((LogBound.const sieveConst_pos.le).mul (a.add b)).mul a).mul meanLoss_bound

lemma groupCost_bound (bp : 0 ≤ B) : LogBound (fun X => groupCost X B) := by
  have l := LogBound.lg.rpow bp
  have a := (LogBound.const sieveConst_pos.le).mul
    ((LogBound.const (by norm_num : (0:ℝ) ≤ 2048)).add
      ((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l))
  have b := (LogBound.const (by norm_num : (0:ℝ) ≤ 65537)).add
    ((LogBound.const (by norm_num : (0:ℝ) ≤ 4)).mul l)
  have d := (((LogBound.const (by norm_num : (0:ℝ) ≤ 576)).mul
    (boxLoss_bound bp)).mul l).mul LogBound.twice
  exact a.add (b.add d)

lemma groupLoss_bound (bp : 0 ≤ B) : LogBound (fun X => groupLoss X B) := by
  have t := ((LogBound.const (by norm_num : (0:ℝ) ≤ 8192)).mul
    (groupCost_bound bp)).mul meanLoss_bound
  exact (boxLoss_bound bp).add (t.mul (LogBound.const
    (by norm_num : (0:ℝ) ≤ 3072^2+3072)))

lemma pickLoss_bound (bp : 0 ≤ B) (kp : 1 ≤ K) : LogBound (fun X => pickLoss X B K) := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have n : LogBound cellCount := ((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l).mul
    (((LogBound.const (by norm_num : (0:ℝ) ≤ 300)).mul l).pow 10)
  have a := ((LogBound.const (zero_le_one.trans kp)).mul l).pow 4
  have b := (((LogBound.const (by norm_num : (0:ℝ) ≤ 2)).mul (a.pow 10)).pow 10).mul a
  have e := (b.rpow (by norm_num : (0:ℝ) ≤ 31/16)).mul
    (LogBound.const (zero_le_one.trans heightCost_one))
  exact (n.mul (groupLoss_bound bp)).add e

end
end GoldbachReview
