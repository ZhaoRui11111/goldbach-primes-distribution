import MajorFibres

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

variable {m q p : ℕ} [NeZero m] {S : Finset ℕ}

def majorSift (d : q ∣ m) (a N : ℕ) (S : Finset ℕ) :=
  (majorLifts d a).filter fun r => ∀ j ∈ S, ∀ h : j ∣ m,
    ZMod.castHom h (ZMod j) r ≠ 0 ∧ ZMod.castHom h (ZMod j) r ≠ (N:ZMod j)

lemma major_shift (d : q ∣ m) (a N : ℕ) {t : ℕ} (td : q*(∏ j ∈ S, j) ∣ t) (r : ZMod m) :
    r+t ∈ majorSift d a N S ↔ r ∈ majorSift d a N S := by
  have tq := (Nat.dvd_mul_right q _).trans td
  have tz (j : ℕ) (hj : j ∈ S) : (t:ZMod j) = 0 :=
    (ZMod.natCast_eq_zero_iff t j).mpr
      (((dvd_prod_of_mem (fun x : ℕ => x) hj).trans (Nat.dvd_mul_left _ _)).trans td)
  simp only [majorSift,mem_filter,major_lift_test,map_add,map_natCast,
    (ZMod.natCast_eq_zero_iff t q).mpr tq,add_zero]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by
    simp only [tz j hj,add_zero]

lemma major_sift_step (d : q ∣ m) (a N : ℕ) (hp : p.Prime) (pm : p ∣ m)
    (cp : p.Coprime (q*(∏ j ∈ S,j))) :
    ((majorSift d a N (insert p S)).card:ℝ) =
      (majorSift d a N S).card * localDensity N p := by
  let ip : NeZero p := ⟨hp.ne_zero⟩
  let f := ZMod.castHom pm (ZMod p)
  have h := major_fibres (majorSift d a N S) f.toAddMonoidHom (fun y => by
    obtain ⟨t,u,v⟩ := Nat.chineseRemainder cp y.val 0
    refine ⟨t,?_,major_shift d a N (Nat.modEq_zero_iff_dvd.mp v)⟩
    change f (t:ZMod m) = y
    rw [map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr u,ZMod.natCast_zmod_val])
    (majorAllowed p N)
  have e : (majorSift d a N S).filter (fun r => f.toAddMonoidHom r ∈ majorAllowed p N) =
      majorSift d a N (insert p S) := by
    ext r
    have y (v : ZMod p) : v ∈ majorAllowed p N ↔ v ≠ 0 ∧ v ≠ N := by
      simp [majorAllowed]
    rw [mem_filter,y,majorSift,majorSift,mem_filter,mem_filter]
    constructor
    · rintro ⟨⟨u,v⟩,w⟩
      refine ⟨u,fun j hj h => ?_⟩
      rcases mem_insert.mp hj with rfl | i
      · exact w
      · exact v j i h
    · rintro ⟨u,v⟩
      exact ⟨⟨u,fun j hj => v j (mem_insert_of_mem hj)⟩,v p (mem_insert_self _ _) pm⟩
  rw [ZMod.card,major_allowed_card] at h
  apply mul_right_cancel₀ (show (p:ℝ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [← e]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using! h

lemma major_sift_product (d : q ∣ m) (a N : ℕ) (sub : S ⊆ m.primeFactors \ q.primeFactors) :
    ((majorSift d a N S).card:ℝ) =
      (majorLifts d a).card * ∏ j ∈ S, localDensity N j := by
  have qp := Nat.pos_of_dvd_of_pos d (NeZero.pos m)
  induction S using Finset.induction_on with
  | empty => simp [majorSift]
  | @insert p S hp ih =>
    have ss := (subset_insert p S).trans sub
    obtain ⟨m₁,m₂⟩ := mem_sdiff.mp (sub (mem_insert_self p S))
    obtain ⟨p₁,p₂,_⟩ := Nat.mem_primeFactors.mp m₁
    have c : p.Coprime (q*(∏ j ∈ S,j)) := by
      refine Nat.coprime_mul_iff_right.mpr ⟨p₁.coprime_iff_not_dvd.mpr
        (fun h => m₂ (Nat.mem_primeFactors.mpr ⟨p₁,h,qp.ne'⟩)),Nat.Coprime.prod_right ?_⟩
      intro j hj
      have j₁ := Nat.prime_of_mem_primeFactors (mem_sdiff.mp (ss hj)).1
      exact p₁.coprime_iff_not_dvd.mpr
        (fun h => hp (((Nat.prime_dvd_prime_iff_eq p₁ j₁).mp h).symm ▸ hj))
    rw [major_sift_step d a N p₁ p₂ c,ih ss,prod_insert hp]
    ring

end GoldbachReview
end
