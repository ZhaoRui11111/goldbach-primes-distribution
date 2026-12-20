import MajorInversion

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

variable {m q p : ℕ} [NeZero m]

lemma major_fibres {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (E : Finset G) (f : G →+ H)
    (mov : ∀ y : H, ∃ t : G, f t = y ∧ ∀ r, r+t ∈ E ↔ r ∈ E)
    (B : Finset H) :
    ((E.filter (fun r => f r ∈ B)).card:ℝ) * Fintype.card H =
      (E.card:ℝ)*B.card := by
  have uniform (y : H) : (E.filter fun r => f r = y).card = (E.filter fun r => f r = 0).card := by
    obtain ⟨t,u,v⟩ := mov y
    symm
    refine card_bij (fun r _ => r+t) ?_ (fun _ _ _ _ e => add_right_cancel e) ?_
    · intro r hr
      obtain ⟨a,b⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨(v _).mpr a,by rw [map_add,b,u,zero_add]⟩
    · intro r hr
      obtain ⟨a,b⟩ := mem_filter.mp hr
      exact ⟨r-t,mem_filter.mpr ⟨(v _).mp (by rwa [sub_add_cancel]),
        by rw [map_sub,b,u,sub_self]⟩,sub_add_cancel _ _⟩
  have count (U : Finset H) : (E.filter fun r => f r ∈ U).card =
      U.card*(E.filter fun r => f r = 0).card := by
    rw [← sum_card_fiberwise_eq_card_filter]
    simp only [uniform,sum_const,smul_eq_mul]
  have h := count univ
  rw [filter_true_of_mem (fun _ _ => mem_univ _),card_univ] at h
  rw [count,h]
  push_cast
  ring

lemma major_lifts_card [NeZero q] (d : q ∣ m) (a : ℕ) :
    ((majorLifts d a).card:ℝ)*q = m := by
  let f := ZMod.castHom d (ZMod q)
  have h := major_fibres univ f.toAddMonoidHom
    (fun y => by
      obtain ⟨r,e⟩ := ZMod.castHom_surjective d y
      exact ⟨r,e,fun _ => by simp⟩) {(a:ZMod q)}
  simpa [majorLifts,f,ZMod.card] using! h

def majorAllowed (p N : ℕ) [NeZero p] : Finset (ZMod p) := univ \ {0,↑N}

lemma major_allowed_card [NeZero p] (N : ℕ) :
    ((majorAllowed p N).card:ℝ) = p * localDensity N p := by
  rw [majorAllowed,card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),
    card_univ,ZMod.card,localDensity,mul_sub,mul_one,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne p : (p:ℝ) ≠ 0)]
  by_cases d : p ∣ N
  · simp [excluded,d,(ZMod.natCast_eq_zero_iff N p).mpr d]
  · have ne : (0:ZMod p) ≠ N := Ne.symm (mt (ZMod.natCast_eq_zero_iff N p).mp d)
    simp [excluded,d,ne]

end GoldbachReview
end
