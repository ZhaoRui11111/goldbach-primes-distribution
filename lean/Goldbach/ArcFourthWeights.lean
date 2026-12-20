import ArcFourthCounts

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

variable {f : ℕ}

abbrev ArcPairIndex (f : ℕ) := Sample f × Sample f

def arcDelta (x y : ArcPairIndex f) := (arcPair x).2 - (arcPair y).2

lemma arcPair_iff (x y : ArcPairIndex f) (j : ℤ) :
    arcPair x - arcPair y = (0,j) ↔ (arcPair x).1 = (arcPair y).1 ∧ arcDelta x y = j := by
  simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,sub_eq_zero,arcDelta]

theorem arcPairs_decay (W : Finset (Sample f)) :
    (∑ x ∈ W ×ˢ W, ∑ y ∈ W ×ˢ W, if (arcPair x).1 = (arcPair y).1
      then 1/heightWeight (arcDelta x y) else 0) ≤ (W.addEnergy W : ℝ)*heightCost := by
  let U := W ×ˢ W
  let S := (U ×ˢ U).image fun z => arcDelta z.1 z.2
  have p (x : ArcPairIndex f) (hx : x ∈ U) (y : ArcPairIndex f) (hy : y ∈ U) :
      (if (arcPair x).1 = (arcPair y).1 then 1/heightWeight (arcDelta x y) else 0) =
      ∑ j ∈ S, (if arcPair x - arcPair y = (0,j) then (1:ℝ) else 0) * (1/heightWeight j) := by
    have m : arcDelta x y ∈ S := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    rw [sum_eq_single_of_mem _ m]
    · simp [arcPair_iff]
    · intro j _ ne
      simp [arcPair_iff,Ne.symm ne]
  refine le_trans (sum_le_sum fun x hx => sum_le_sum fun y hy => (p x hx y hy).le) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (height_sum S) (Nat.cast_nonneg _))
  rw [mul_sum]
  conv_lhs =>
    arg 2; ext x
    rw [sum_comm (t:=S)]
  rw [sum_comm (t:=S)]
  refine sum_le_sum fun j _ => ?_
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (arcPairs_delta W (0,j)) (by unfold heightWeight; positivity)

end
end GoldbachReview
