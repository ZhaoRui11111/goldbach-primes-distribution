import WindowSplit

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def arcPair (z : G × G) := z.1+z.2

def arcPairs (W : Finset G) (x : G) : ℝ :=
  ((W ×ˢ W).filter fun z => arcPair z = x).card

theorem arcPairs_square (W : Finset G) :
    (∑ t ∈ W+W, arcPairs W t ^ 2) = (W.addEnergy W : ℝ) := by
  rw [pairEnergy]
  simp only [Nat.cast_sum,Nat.cast_pow,arcPairs,arcPair]
  rfl

theorem arcPairs_shift_sq (W : Finset G) (d : G) :
    (∑ t ∈ W+W, arcPairs W (t+d) ^ 2) ≤ (W.addEnergy W : ℝ) := by
  let T := (W+W).image (· + d)
  have inj : Set.InjOn (· + d) ↑(W+W : Finset G) := fun _ _ _ _ t => add_right_cancel t
  rw [← arcPairs_square,← sum_image (f:=fun t => arcPairs W t ^ 2) inj]
  calc
    _ ≤ ∑ t ∈ T ∪ (W+W), arcPairs W t ^ 2 :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      refine (sum_subset subset_union_right ?_).symm
      intro t _ h
      have e : ((W ×ˢ W).filter fun z => arcPair z = t) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun z hz => h ?_
        obtain ⟨m,rfl⟩ := mem_filter.mp hz
        exact add_mem_add (mem_product.mp m).1 (mem_product.mp m).2
      simp [arcPairs,e]

theorem arcPairs_shift (W : Finset G) (d : G) :
    (∑ t ∈ W+W, arcPairs W t * arcPairs W (t+d)) ≤ (W.addEnergy W : ℝ) := by
  have h : (∑ t ∈ W+W, arcPairs W t * arcPairs W (t+d)) ≤
      ∑ t ∈ W+W, (arcPairs W t^2+arcPairs W (t+d)^2)/2 := by
    refine sum_le_sum fun t _ => ?_
    nlinarith [sq_nonneg (arcPairs W t-arcPairs W (t+d))]
  rw [← sum_div,sum_add_distrib,arcPairs_square] at h
  linarith [arcPairs_shift_sq W d]

theorem arcPairs_delta (W : Finset G) (d : G) :
    (∑ x ∈ W ×ˢ W, ∑ y ∈ W ×ˢ W, if arcPair x - arcPair y = d then (1:ℝ) else 0) ≤
      (W.addEnergy W : ℝ) := by
  have m : ∀ y ∈ W ×ˢ W, arcPair y ∈ W+W :=
    fun _ hy => add_mem_add (mem_product.mp hy).1 (mem_product.mp hy).2
  rw [sum_comm,← sum_fiberwise_of_maps_to m]
  refine le_trans (sum_le_sum ?_) (arcPairs_shift W d)
  intro t _
  have h (y : G × G) (hy : y ∈ (W ×ˢ W).filter fun z => arcPair z = t) :
      (∑ x ∈ W ×ˢ W, if arcPair x - arcPair y = d then (1:ℝ) else 0) =
        arcPairs W (t+d) := by
    simp only [sub_eq_iff_eq_add,(mem_filter.mp hy).2,add_comm d t,← sum_filter,
      sum_const,nsmul_eq_mul,mul_one,arcPairs]
  refine le_trans (sum_le_sum fun y hy => (h y hy).le) ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_rfl

end
end GoldbachReview
