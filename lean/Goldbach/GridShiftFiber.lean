import GridShiftBasic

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



variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

lemma GridLine.denom_dvd (qp : 0 < q) (h : GridLine q g Q p x)
    (k : GridLine q g Q u x) : p.1/g ∣ u.1/g := by
  obtain ⟨a,ha⟩ := h.equation qp
  obtain ⟨b,hb⟩ := k.equation qp
  apply h.coprime.dvd_of_dvd_mul_left
  rw [← Int.natCast_dvd_natCast]
  refine ⟨(a-b)*(↑(u.1/g):ℤ) + ↑(q/g)*(u.2:ℤ),?_⟩
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_natCast,Nat.cast_mul]
  linear_combination (↑(u.1/g):ℝ) * ha - (↑(p.1/g):ℝ) * hb

lemma GridLine.eq_pair (qp : 0 < q) (h : GridLine q g Q p x)
    (k : GridLine q g Q u x) (e : p.2/(p.1/g) = u.2/(u.1/g)) : p = u := by
  have d := Nat.dvd_antisymm (h.denom_dvd qp k) (k.denom_dvd qp h)
  have hd : p.1 = u.1 := by rw [← h.cancel,d,k.cancel]
  obtain ⟨a,ha⟩ := h.equation qp
  obtain ⟨b,hb⟩ := k.equation qp
  rw [← d] at hb e
  have m : p.2 ≡ u.2 [MOD (p.1/g)] := by
    have c : (p.1/g).Coprime (q/g) :=
      (Nat.coprime_mul_iff_right.mp h.coprime).1
    apply Nat.ModEq.cancel_left_of_coprime c
    rw [Nat.modEq_iff_dvd]
    refine ⟨b-a,?_⟩
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Nat.cast_mul]
    linear_combination hb - ha
  refine Prod.ext hd ?_
  have z := Nat.mod_add_div p.2 (p.1/g)
  rw [show p.2 % (p.1/g) = u.2 % (p.1/g) from m,e,Nat.mod_add_div] at z
  exact z.symm

theorem grid_multiplicity (qp : 0 < q) (S : Finset (ℕ × ℕ))
    (h : ∀ p ∈ S, GridLine q g Q p x) : S.card ≤ g := by
  let f := fun p : ℕ × ℕ => p.2/(p.1/g)
  have e : Set.InjOn f S := fun _ ha _ hb he => (h _ ha).eq_pair qp (h _ hb) he
  rw [← card_image_of_injOn e]
  refine (card_le_card (show S.image f ⊆ range g from ?_)).trans_eq (card_range _)
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  have t := h p hp
  exact mem_range.mpr ((Nat.div_lt_iff_lt_mul t.npos).mpr (t.small.trans_eq t.cancel.symm))

lemma GridLine.sep (qp : 0 < q) (Qp : 0 < Q) (h : GridLine q g Q p x)
    (k : GridLine q g Q u y) (ne : x ≠ y) :
    (g:ℝ)^2/(q*Q^2) ≤ |x-y| := by
  obtain ⟨a,ha⟩ := h.equation qp
  obtain ⟨b,hb⟩ := k.equation qp
  let z : ℤ := (a*↑(p.1/g) - ↑(q/g)*↑p.2)*↑(u.1/g) -
    (b*↑(u.1/g) - ↑(q/g)*↑u.2)*↑(p.1/g)
  have e : (z:ℝ) = (x-y) * q * ↑(p.1/g) * ↑(u.1/g) := by
    unfold z
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    rw [← ha,← hb]
    ring
  have zp : z ≠ 0 := by
    have p1 := h.npos
    have p2 := k.npos
    have t : (z:ℝ) ≠ 0 := by
      rw [e]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ne)
        (by positivity)) (by positivity)) (by positivity)
    exact fun he => t (by simp [he])
  have w : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs zp
  simp only [e,abs_mul,Nat.abs_cast] at w
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ |x-y| * q * ↑(p.1/g) * ↑(u.1/g) * (g:ℝ)^2 := le_mul_of_one_le_left (by positivity) w
    _ = |x-y| * (q * ((p.1:ℝ) * (u.1:ℝ))) := by
      rw [← show (g:ℝ) * ↑(p.1/g) = p.1 by exact_mod_cast h.cancel,
        ← show (g:ℝ) * ↑(u.1/g) = u.1 by exact_mod_cast k.cancel]
      ring
    _ ≤ _ := by rw [sq]; gcongr <;> first | exact h.bound | exact k.bound

end
end GoldbachReview
