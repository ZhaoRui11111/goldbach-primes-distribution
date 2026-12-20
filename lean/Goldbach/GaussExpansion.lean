import GaussSources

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

variable {q a n : ℕ} [NeZero q] {s t : Source}

lemma unit_character_kernel (x y : ZMod q) (hy : IsUnit y) :
    (∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ y) =
      if x = y then (q.totient : ℂ) else 0 := by
  by_cases h : IsUnit x
  · have u : Ring.inverse x = x⁻¹ := by
      obtain ⟨w,rfl⟩ := h
      rw [Ring.inverse_unit,ZMod.inv_coe_unit]
    simp only [MulChar.inv_apply,u]
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ h y
  · rw [ite_eq_right (show x ≠ y from fun e => h (e.symm ▸ hy))]
    exact sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit _ h,zero_mul]

theorem gauss_inversion_unit {y : ZMod q} (hy : IsUnit y) :
    (∑ χ : DirichletCharacter ℂ q, shiftedGaussSum χ⁻¹ 1 * χ y) =
      (q.totient:ℂ) * ZMod.stdAddChar y := by
  simp only [gaussSum_one_eq_mathlib,gaussSum,sum_mul]
  rw [sum_comm]
  have z (x : ZMod q) :
      (∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * ZMod.stdAddChar x * χ y) =
        if x = y then (q.totient:ℂ) * ZMod.stdAddChar x else 0 := by
    simp_rw [mul_right_comm _ (ZMod.stdAddChar x),← sum_mul,unit_character_kernel x y hy]
    split <;> simp
  simp_rw [z]
  simp

lemma stdAddChar_mul_nat (q a n : ℕ) [NeZero q] :
    ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)) = e ((a:ℝ)*n/q) := by
  have h := ZMod.stdAddChar_coe (N:=q) ((a:ℤ)*n)
  unfold e
  push_cast at h ⊢
  rw [h]
  congr 1
  ring

def arcValue (q a n : ℕ) [NeZero q] :=
  ∑ s ∈ arcSources q, arcFactor q a s * originValue s n

theorem arcValue_unit (ha : a.Coprime q) (hn : n.Coprime q) :
    arcValue q a n = e ((a:ℝ)*n/q) := by
  let g := fun χ : DirichletCharacter ℂ q =>
    shiftedGaussSum χ⁻¹ 1 * χ ((a:ZMod q)*n)
  have h : IsUnit ((a:ZMod q)*n) :=
    ((ZMod.isUnit_iff_coprime a q).mpr ha).mul ((ZMod.isUnit_iff_coprime n q).mpr hn)
  have k : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  calc
    _ = (∑ s ∈ arcSources q, g (arcChar q s)) / (q.totient:ℂ) := by
      rw [sum_div]
      refine sum_congr rfl fun s hs => ?_
      have o : arcChar q s n = originValue s n := by
        have d := (arcSources_mem.mp hs).1
        rw [arcChar_eq d,raised_nat s d hn]
      rw [arcFactor,← o]
      unfold g
      rw [map_mul]
      ring
    _ = _ := by
      rw [sum_arcSources]
      unfold g
      rw [gauss_inversion_unit h,stdAddChar_mul_nat,mul_div_cancel_left₀ _ k]

theorem arcValue_bound (q a n : ℕ) [NeZero q] :
    ‖arcValue q a n‖ ≤ √(q:ℝ) := by
  have p : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  calc
    _ ≤ ∑ _s ∈ arcSources q, √(q:ℝ) / (q.totient:ℝ) := by
      apply norm_sum_le_of_le
      intro s hs
      rw [norm_mul]
      have d := Nat.le_of_dvd (NeZero.pos q) (arcSources_mem.mp hs).1
      exact (mul_le_of_le_one_right (norm_nonneg _) (s.2.norm_le_one _)).trans
        ((arcFactor_bound hs a).trans (div_le_div_of_nonneg_right
          (sqrt_le_sqrt (Nat.cast_le.mpr d)) p.le))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_arcSources,mul_div_cancel₀ _ p.ne']

end
end GoldbachReview
