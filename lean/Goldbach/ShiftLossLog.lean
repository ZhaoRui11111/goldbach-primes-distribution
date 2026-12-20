import ShiftSelection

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


variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}
variable {G δ ν σ A C : ℝ}

lemma shift_width_log (gp : 0 ≤ G) : LogBound (fun X => (primeWidth X G)⁻¹) := by
  obtain ⟨a,p,h⟩ := LogBound.lg.rpow (by positivity : 0 ≤ 2*G+40)
  refine ⟨a,p,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with X m xp
  rw [primeWidth,rpow_neg (log_pos xp).le,inv_inv]
  exact m

def largeBudget (X η : ℝ) :=
  6*log (2*X)^2 * (12*(1024*η⁻¹)*exp 16*(1+log X)^2)

def selectedMajor (X D G C : ℝ) :=
  (log X^C)^(32/31:ℝ) * (largeBudget X (primeWidth X G))^(30/31:ℝ) *
    (shiftLoss X D (primeWidth X G))^(1/31:ℝ)

lemma selected_major (xp : 1 < X) (wp : 0 < W) (hp : 0 < primeWidth X G)
    (low : primeWidth X G * X ≤ 1024*W) (D C : ℝ) :
    selectedPrice X D (primeWidth X G) C W ≤ selectedMajor X D G C := by
  have h := log_pos xp
  have d := shiftLoss_nn xp.le D (primeWidth X G)
  have b : X/W ≤ 1024*(primeWidth X G)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ wp hp]
    linarith
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (shiftBudget_nn xp wp) ?_ (by norm_num : (0:ℝ) ≤ 30/31))
    (by positivity)) (by positivity)
  unfold shiftBudget operatorCost largeBudget
  gcongr

lemma selected_major_log (gp : 0 ≤ G) (dp : 0 < D) (cp : 0 ≤ C) :
    LogBound (fun X => selectedMajor X D G C) := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have k := shift_width_log gp
  have a := LogBound.const (by norm_num : (0:ℝ) ≤ 6)
  have e := LogBound.const (by positivity : 0 ≤ exp 16)
  have t := LogBound.twice.pow 2
  have w := (LogBound.const (by norm_num : (0:ℝ) ≤ 1024)).mul k
  have q := (a.mul t).mul ((((LogBound.const (by norm_num : (0:ℝ) ≤ 12)).mul w).mul e).mul (l.pow 2))
  have r := (LogBound.const (by norm_num : (0:ℝ) ≤ 2)).mul
    (((LogBound.const dp.le).mul (k.pow 3)).pow 2)
  have z := ((((a.mul l).pow 2).mul r).mul l).mul
    ((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul t)
  simp only [selectedMajor,shiftLoss,basisCost,coordinateCost,div_eq_mul_inv D,← inv_pow]
  exact (((LogBound.lg.rpow cp).rpow (by norm_num : (0:ℝ) ≤ 32/31)).mul
    (q.rpow (by norm_num : (0:ℝ) ≤ 30/31))).mul (z.rpow (by norm_num : (0:ℝ) ≤ 1/31))


end
end GoldbachReview
