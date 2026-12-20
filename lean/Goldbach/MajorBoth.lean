import MajorSift

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

variable {m q p a N : ℕ} [NeZero m]

lemma major_unit_test (r : ZMod m) : r.val.Coprime m ↔
    ∀ j ∈ m.primeFactors, ∀ h : j ∣ m, ZMod.castHom h (ZMod j) r ≠ 0 := by
  have eq (j : ℕ) (h : j ∣ m) :
      ZMod.castHom h (ZMod j) r = 0 ↔ j ∣ r.val := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast (ZMod.castHom h (ZMod j)),ZMod.natCast_zmod_val]
  constructor
  · intro u j hj h t
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨j,Nat.prime_of_mem_primeFactors hj,(eq _ h).mp t,h⟩) u
  · intro u
    by_contra n
    obtain ⟨p,hp,pr,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
    exact u p (Nat.mem_primeFactors.mpr ⟨hp,pm,NeZero.ne _⟩) pm ((eq _ pm).mpr pr)

lemma major_both_test (N : ℕ) (r : ZMod m) :
    r.val.Coprime m ∧ ((N:ZMod m)-r).val.Coprime m ↔
    ∀ j ∈ m.primeFactors, ∀ h : j ∣ m,
      ZMod.castHom h (ZMod j) r ≠ 0 ∧ ZMod.castHom h (ZMod j) r ≠ (N:ZMod j) := by
  rw [major_unit_test,major_unit_test]
  simp only [map_sub,map_natCast,sub_ne_zero,forall_and]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ne_comm

def majorBoth (d : q ∣ m) (a N : ℕ) :=
  (majorLifts d a).filter fun r => r.val.Coprime m ∧ ((N:ZMod m)-r).val.Coprime m

lemma major_sift_exact [NeZero q] (d : q ∣ m) (ha : admissible N q a) :
    majorBoth d a N = majorSift d a N (m.primeFactors \ q.primeFactors) := by
  ext r
  rw [majorBoth,majorSift,mem_filter,mem_filter,major_both_test]
  refine and_congr_right fun hr => ⟨fun w j hj => w j (mem_sdiff.mp hj).1,?_⟩
  intro w j hj h
  by_cases jp : j ∈ q.primeFactors
  · have jq := Nat.dvd_of_mem_primeFactors jp
    have z : ZMod.castHom h (ZMod j) r = a := by
      have e := congrArg (ZMod.castHom jq (ZMod j)) ((major_lift_test d a r).mp hr)
      rw [map_natCast,← RingHom.comp_apply,ZMod.castHom_comp] at e
      exact e
    rw [z]
    have j0 := Nat.prime_of_mem_primeFactors jp
    have l : ¬ j ∣ a := fun u => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨j,j0,u,jq⟩) ha.2.1
    have g : ¬ j ∣ N+q-a := fun u =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨j,j0,u,jq⟩) ha.2.2
    refine ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp l,fun e => g ?_⟩
    have lo : a ≤ N+q := by have := ha.1; omega
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub lo,Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr jq,e,add_zero,sub_self]
  · exact w j (mem_sdiff.mpr ⟨hj,jp⟩) h

theorem major_both_count [NeZero q] (d : q ∣ m) (ha : admissible N q a) (ev : Even N) :
    ((majorBoth d a N).card:ℝ) = admissibleCount N m/admissibleCount N q := by
  rw [eq_div_iff (admissibleCount_pos ev (NeZero.pos q)).ne',major_sift_exact d ha,
    major_sift_product d a N (Subset.refl _),admissibleCount,admissibleCount]
  have t := prod_sdiff (f:=localDensity N) (Nat.primeFactors_mono d (NeZero.ne m))
  rw [← t]
  linear_combination ((∏ j ∈ m.primeFactors \ q.primeFactors, localDensity N j) *
    (∏ j ∈ q.primeFactors, localDensity N j)) * major_lifts_card d a

end GoldbachReview
end
