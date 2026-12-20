import GridShiftPicked
import GridShiftAccumulate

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

def gridRow (X G B σ : ℝ) (i r : ℕ) (x : ℝ) :=
  ∑ u ∈ activeSet (slots r) (depth X) X (primeWidth X G), ‖gridPickedOp X G B σ i x r u‖^2

def gridRows (X G B σ : ℝ) (i : ℕ) (x : ℝ) :=
  ∑ r ∈ range 5, gridRow X G B σ i r x

lemma grid_picked_major (xp : 1 < X) (G B σ : ℝ) (hx : x ∈ shiftDomain) :
    circleChosen X G B σ x ^ 2 ≤ foldCost X * ∑ i ∈ gridScales X, gridRows X G B σ i x := by
  obtain ⟨i,hi,e⟩ := grid_picked_tile xp G B σ hx
  rw [e]
  refine (arcFold_sq xp (primeWidth X G) (gridPickedOp X G B σ i x)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (foldCost_nonneg X)
  exact single_le_sum (f:=fun j => gridRows X G B σ j x)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hi

lemma grid_paid_rows (xp : 1 < X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (dp : 0 ≤ D) (i : ℕ)
    (h : ∀ r, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X (primeWidth X G),
      shiftForm X θ T t s (fun x => ‖gridPickedOp X G B σ i x r u‖^2) ≤ D) :
    GridPaid X θ T t s (gridRows X G B σ i) (foldCost X * D) := by
  let L := (8*(1+log X))^10
  have lp : 0 ≤ L := by unfold L; positivity
  have row (r : ℕ) (hr : r ∈ range 5) :
      GridPaid X θ T t s (gridRow X G B σ i r) (L*D) := by
    have p := mem_range.mp hr
    apply GridPaid.sum xp.le th ss dp _ (active_count_log (slots_small p) xp (primeWidth X G))
      (fun u x => ‖gridPickedOp X G B σ i x r u‖^2)
    intro u hu
    have wp : 0 < volumeScale (slots r) (extendIndex u) :=
      zero_lt_one.trans_le (volume_one _ _)
    exact ⟨operator_integrable _ xp wp _ _ _,h r p u hu⟩
  rw [foldCost,mul_assoc]
  exact GridPaid.sum xp.le th ss (mul_nonneg lp dp) (range 5)
    (by norm_num : ((range 5).card:ℝ) ≤ 1024) (gridRow X G B σ i) row

theorem grid_shift_assemble (xp : 1 < X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (dp : 0 ≤ D) (h : ∀ i : ℕ, (2:ℝ)^i ≤ X^(1/2:ℝ) → ∀ r, r < 5 →
      ∀ u ∈ activeSet (slots r) (depth X) X (primeWidth X G),
        shiftForm X θ T t s (fun x => ‖gridPickedOp X G B σ i x r u‖^2) ≤ D) :
    IntegrableOn (fun x => circleChosen X G B σ x ^ 2) shiftDomain ∧
    shiftForm X θ T t s (fun x => circleChosen X G B σ x ^ 2) ≤ gridFoldLoss X * D := by
  have c : ((gridScales X).card:ℝ) ≤ 8*(1+log X) := by
    refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact depth_bound xp
  have m := GridPaid.sum xp.le th ss (mul_nonneg (foldCost_nonneg X) dp) _ c
    (gridRows X G B σ) (fun i hi => grid_paid_rows xp th ss dp i (h i (mem_filter.mp hi).2))
  rw [show gridFoldLoss X * D =
      foldCost X * (8*(1+log X) * (foldCost X*D)) by unfold gridFoldLoss; ring]
  exact GridPaid.compare xp.le th ss (foldCost_nonneg X)
    ((chosen_measurable X (primeWidth X G) B σ).pow_const 2) (fun _ => sq_nonneg _)
    (fun _ hx => grid_picked_major xp G B σ hx) m

end
end GoldbachReview
