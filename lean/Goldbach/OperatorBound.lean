import OperatorMajorant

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

variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}

def operatorCost (X W : ℝ) := 12*(X/W)*exp 16*(1+log X)^2

lemma operator_integrable (hw : ContDiff ℝ ∞ w) (x : 1 < X) (wp : 0 < W)
    (B : ℝ) (i : ℕ) (b : SourcePoint → ℂ) :
    IntegrableOn (fun y => ‖arcOperator hw X W B i b y‖^2) (Set.Ioc 0 1) := by
  have xp : 0 < X := by linarith
  let Q := maxSource X (2^i)
  have g : Integrable (fun y => ∑ q ∈ Icc 1 Q, branchSum hw X W (2^i) B b q y) :=
    integrable_finsetSum _ fun _ h => branchSum_integrable hw xp wp _ _ _ (mem_Icc.mp h).1
  refine g.integrableOn.mono' ((arcOperator_measurable hw X W B i b).norm.pow_const
    2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact operator_point hw x _ _ _ _ ⟨hy.1.le,hy.2⟩

/-- Equation (8) for the actual, disjoint, measurable assignment on one period.
    Includes both endpoints of the list of possible numerators. -/
theorem operator8 (hw : ContDiff ℝ ∞ w) (hb : ∀ v, ‖w v‖ ≤ 1)
    (x : 1 < X) (wp : 0 < W) (B : ℝ) (i : ℕ) (b : SourcePoint → ℂ) :
    X * (∫ y in (0:ℝ)..1, ‖arcOperator hw X W B i b y‖^2) ≤
      operatorCost X W * ∑ z ∈ fullWindow X (2^i) B, ‖b z‖^2 := by
  let F := (2:ℝ)^i
  have fp : 1 ≤ F := one_le_pow₀ (by norm_num)
  have xp : 0 < X := by linarith
  let Q := maxSource X F
  let G := fun y => ∑ q ∈ Icc 1 Q, branchSum hw X W F B b q y
  have g : Integrable G :=
    integrable_finsetSum _ fun _ h => branchSum_integrable hw xp wp _ _ _ (mem_Icc.mp h).1
  have l : (∫ y in (0:ℝ)..1, ‖arcOperator hw X W B i b y‖^2) ≤ ∫ y, G y := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine le_trans ?_ (setIntegral_le_integral (s:=Set.Ioc 0 1) g
      (Eventually.of_forall fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) g.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact operator_point hw x _ _ _ _ ⟨hy.1.le,hy.2⟩
  refine (mul_le_mul_of_nonneg_left l xp.le).trans ?_
  unfold G
  rw [integral_finsetSum _ (fun q h => branchSum_integrable hw xp wp F B b
    (q:=q) (mem_Icc.mp h).1),mul_sum]
  refine (sum_le_sum (fun q h => branch_sum_bound hw hb xp wp F B b q (mem_Icc.mp h).1)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (source_average x fp B b) (by positivity :
    0 ≤ 2*(X/W * exp 16))).trans_eq ?_
  unfold operatorCost F
  ring

def belowCut (X : ℝ) (b : SourcePoint → ℂ) (z : SourcePoint) :=
  if ‖b z‖ < 1/X^2 then b z else 0

theorem operator_small (hw : ContDiff ℝ ∞ w) (hb : ∀ v, ‖w v‖ ≤ 1)
    (x : 1 < X) (lg : 1 ≤ log X) (wp : 0 < W) (bp : 0 ≤ B) (i : ℕ)
    (b : SourcePoint → ℂ) :
    X * (∫ y in (0:ℝ)..1, ‖arcOperator hw X W B i (belowCut X b) y‖^2) ≤
      operatorCost X W * (6*log X^B/X^3) := by
  have xp : 0 < X := by linarith
  refine (operator8 hw hb x wp B i (belowCut X b)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by unfold operatorCost; positivity)
  have h := small_coeff_mass x lg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)) bp b
  simpa [sum_filter,belowCut,apply_ite (fun z : ℂ => ‖z‖),ite_pow] using h

end
end GoldbachReview
