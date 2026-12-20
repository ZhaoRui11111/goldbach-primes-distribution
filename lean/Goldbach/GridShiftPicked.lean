import ShiftColumn
import ImprovedCircle
import GridShiftChoice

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

lemma grid_mask (q a : ℕ) [NeZero q] (S U : Finset SourcePoint) (sub : U ⊆ S)
    (b : SourcePoint → ℂ) (K : ℤ → ℝ → ℂ) (ξ : ℝ) :
    arcWindow q a S (fun z => if z ∈ U then b z else 0) K ξ =
    arcWindow q a U b K ξ := by
  have eq : S.filter (fun z => z ∈ U) = U := by
    ext z
    exact mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
  conv_rhs => rw [← eq]
  simp only [arcWindow,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : z ∈ U <;> simp [h]

def gridPickedOp (X G B σ : ℝ) (i : ℕ) (x : ℝ) : BoxFunc :=
  fun r u => arcOperator (primeCutoff_smooth (primeWidth X G)) X
    (volumeScale (slots r) (extendIndex u)) B i (fun z =>
      if z ∈ picked (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
        X (2^i) B σ then
          sourceCoeff (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff X z
      else 0) x

def gridScales (X : ℝ) := (range (depth X+1)).filter fun i => (2:ℝ)^i ≤ X^(1/2:ℝ)

lemma grid_picked_tile (xp : 1 < X) (G B σ : ℝ) (hx : x ∈ shiftDomain) :
    ∃ i ∈ gridScales X, circleChosen X G B σ x =
      ‖arcFold X (primeWidth X G) (gridPickedOp X G B σ i x)‖ := by
  have h : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  obtain ⟨⟨q,a⟩,ha,i,hi,b⟩ := tile_cover xp.le h
  have qp : 1 ≤ q := (arcList_iff.mp ha).1.1
  let inst : NeZero q := ⟨by omega⟩
  have big : (q:ℝ)*2^i ≤ X^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    exact tile_size ha b
  refine ⟨i,mem_filter.mpr ⟨hi,(le_mul_of_one_le_left (by positivity)
    (show (1:ℝ) ≤ q by exact_mod_cast qp)).trans big⟩,?_⟩
  rw [circleChosen,circlePart_on _ xp h ha b,arcChosenSum]
  symm
  apply congrArg norm
  apply arcFold_congr
  intro r _ u _
  unfold gridPickedOp
  rw [on_tile _ xp.le _ _ _ _ h ha b,branch_eq_window _ _ _ _ _ _
    (one_le_pow₀ (by norm_num)) big]
  unfold arcPickedAt arcBoxAt
  exact grid_mask _ _ _ (picked (slots r) (extendIndex u) (ingredients (muCut X) r)
    standardCutoff_smooth X (2^i) B σ) (filter_subset _ _) _ _ _

end
end GoldbachReview
