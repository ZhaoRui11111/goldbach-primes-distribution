import ShiftColumn
import ImprovedCircle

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



variable {X θ T t s G B σ D x : ℝ}

def GridPaid (X θ T t s : ℝ) (U : ℝ → ℝ) (D : ℝ) : Prop :=
  IntegrableOn U shiftDomain ∧ shiftForm X θ T t s U ≤ D

lemma GridPaid.sum {ι : Type*} (xp : 1 ≤ X) (th : θ ≤ 1/2)
    (ss : s = 1 ∨ s = -1) {C : ℝ} (dp : 0 ≤ D)
    (I : Finset ι) (c : (I.card:ℝ) ≤ C) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ I, GridPaid X θ T t s (f i) D) :
    GridPaid X θ T t s (fun x => ∑ i ∈ I, f i x) (C*D) := by
  refine ⟨integrable_finsetSum _ (fun i hi => (h i hi).1),?_⟩
  have ig (i : ι) (hi : i ∈ I) :=
    shift_mul_int xp th ss T t (h i hi).1
  unfold shiftForm
  simp_rw [mul_sum]
  rw [integral_finsetSum _ ig]
  refine (sum_le_sum (fun i hi => (h i hi).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right c dp

lemma GridPaid.compare (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    {U V : ℝ → ℝ} {K : ℝ} (kp : 0 ≤ K) (u : Measurable U)
    (up : ∀ x, 0 ≤ U x) (b : ∀ x ∈ shiftDomain, U x ≤ K * V x)
    (h : GridPaid X θ T t s V D) : GridPaid X θ T t s U (K * D) := by
  have iv : IntegrableOn (fun x => K * V x) shiftDomain := h.1.const_mul K
  have iu : IntegrableOn U shiftDomain := by
    refine iv.mono' u.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet shiftDomain from measurableSet_Ioc)]
      with x hx
    rw [Real.norm_of_nonneg (up x)]
    exact b x hx
  refine ⟨iu,le_trans ?_ (mul_le_mul_of_nonneg_left h.2 kp)⟩
  unfold shiftForm
  rw [← integral_const_mul]
  apply setIntegral_mono_on (shift_mul_int xp th ss T t iu)
    ((shift_mul_int xp th ss T t h.1).const_mul K) measurableSet_Ioc
  intro x hx
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (b x hx) (shiftWeight_nn (zero_le_one.trans xp) _ _ _ _ _)

def gridFoldLoss (X : ℝ) := 8*(1+log X)*foldCost X^2

lemma gridFoldLoss_log : LogBound gridFoldLoss := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  exact ((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l).mul (foldCost_log.pow 2)

end
end GoldbachReview
