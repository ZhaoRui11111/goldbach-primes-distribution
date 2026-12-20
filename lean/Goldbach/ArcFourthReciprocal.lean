import ArcFourthFixed

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open Filter
abbrev ArcOutside (J : ℕ) := {j : ℤ // j ∉ Icc (-(J:ℤ)) (J:ℤ)}

variable {J : ℕ}


lemma arc_inv_one {ι : Type*} (jp : 1 ≤ J) (S : Finset ι) (g : ι → ℕ)
    (inj : Set.InjOn g (S : Set ι)) (b : ∀ j ∈ S, J < g j) :
    (∑ j ∈ S, 1/(g j:ℝ)^2) ≤ 1/(J:ℝ) := by
  let u : ι → ℕ := fun i => g i-1
  let N := J + S.sup g
  have inj' : Set.InjOn u (S : Set ι) := by
    intro i hi j hj e
    have a := b i hi
    have c := b j hj
    apply inj hi hj
    unfold u at e
    omega
  have sub : S.image u ⊆ Ico J N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have t := le_sup (f:=g) hj
    have a := b j hj
    rw [mem_Ico]
    unfold u N
    omega
  let G : ℕ → ℝ := fun n => -(1/(n:ℝ))
  have p (n : ℕ) (hn : n ∈ Ico J N) :
      1/((n:ℝ)+1)^2 ≤ G (n+1) - G n := by
    have h : 0 < (n:ℝ) := Nat.cast_pos.mpr (jp.trans (mem_Ico.mp hn).1)
    unfold G
    push_cast
    field_simp
    linarith
  calc
    _ = ∑ n ∈ S.image u, 1/((n:ℝ)+1)^2 := by
      rw [sum_image inj']
      refine sum_congr rfl fun i hi => ?_
      have t : u i + 1 = g i := Nat.sub_add_cancel (by have := b i hi; omega)
      rw [← Nat.cast_add_one,t]
    _ ≤ ∑ n ∈ Ico J N, 1/((n:ℝ)+1)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ n ∈ Ico J N, (G (n+1)-G n) := sum_le_sum p
    _ ≤ _ := by
      rw [sum_Ico_sub _ (by unfold N; omega)]
      unfold G
      linarith [show 0 ≤ 1/(N:ℝ) by positivity]

lemma arc_outside_abs (j : ArcOutside J) : J < (j:ℤ).natAbs := by
  have h := j.property
  rw [mem_Icc] at h
  omega

lemma arc_inv_both (jp : 1 ≤ J) (S : Finset (ArcOutside J)) :
    (∑ j ∈ S, 1/((j:ℤ):ℝ)^2) ≤ 2/(J:ℝ) := by
  let g : ArcOutside J → ℕ := fun j => (j:ℤ).natAbs
  have h (j : ArcOutside J) : ((j:ℤ):ℝ)^2 = (g j:ℝ)^2 := by
    have e : (g j:ℝ) = |((j:ℤ):ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      simp [g]
    rw [e,sq_abs]
  simp_rw [h]
  rw [← sum_filter_add_sum_filter_not S (fun j => 0 ≤ (j:ℤ)),
    show 2/(J:ℝ) = 1/(J:ℝ) + 1/(J:ℝ) by ring]
  refine add_le_add (arc_inv_one jp _ g ?_ (fun j _ => arc_outside_abs j))
    (arc_inv_one jp _ g ?_ (fun j _ => arc_outside_abs j))
  all_goals
    intro i hi j hj e
    have a := (mem_filter.mp hi).2
    have c := (mem_filter.mp hj).2
    apply Subtype.ext
    unfold g at e
    omega

end
end GoldbachReview
