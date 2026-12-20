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

variable {δ a b z : ℝ}

lemma grid_diameter (S : Finset ℝ) (dp : 0 < δ)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |i-j|)
    (ab : a ≤ b) (m : ∀ i ∈ S, a ≤ i ∧ i ≤ b) :
    (S.card:ℝ)*δ ≤ b-a+δ := by
  induction S using Finset.induction_on_max generalizing b with
  | empty => simp; linarith
  | insert i S hi ih =>
    have e : i ∉ S := fun h => (hi i h).false
    obtain ⟨l,r⟩ := m i (mem_insert_self ..)
    rw [card_insert_of_notMem e,Nat.cast_add,Nat.cast_one]
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.cast_zero]
      linarith
    have h' : ∀ j ∈ S, a ≤ j ∧ j ≤ i-δ := by
      intro j hj
      have k := hi j hj
      have w := sep i (mem_insert_self ..) j (mem_insert_of_mem hj) k.ne'
      rw [abs_of_nonneg (sub_nonneg.mpr k.le)] at w
      exact ⟨(m j (mem_insert_of_mem hj)).1,by linarith⟩
    obtain ⟨j,hj⟩ := h
    have t := ih (fun v hv u hu => sep v (mem_insert_of_mem hv) u (mem_insert_of_mem hu))
      ((h' j hj).1.trans (h' j hj).2) h'
    linarith

lemma grid_harmonic (S : Finset ℝ) (dp : 0 < δ) (xp : 0 < X)
    (sep : ∀ i ∈ insert z S, ∀ j ∈ insert z S, i ≠ j → δ ≤ |i-j|)
    (nz : z ∉ S) (close : ∀ i ∈ S, |x-z| ≤ |x-i|) :
    ∑ i ∈ S, (1+X*|x-i|)⁻¹ ≤ (2/(X*δ)) * ∑ n ∈ Icc 1 S.card, (1:ℝ)/n := by
  induction S using Finset.induction_on_max_value (fun i => |x-i|) with
  | empty => simp
  | insert i S e hi ih =>
    have d : ((S.card:ℝ)+1)*δ ≤ 2*|x-i| := by
      have b := grid_diameter (insert z (insert i S)) dp sep
        (show x-|x-i| ≤ x+|x-i| by linarith [abs_nonneg (x-i)]) (by
          intro y hy
          have t : |x-y| ≤ |x-i| := by
            rcases mem_insert.mp hy with rfl|h
            · exact close i (mem_insert_self ..)
            rcases mem_insert.mp h with rfl|h
            · exact le_rfl
            exact hi y h
          constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)])
      rw [card_insert_of_notMem nz,card_insert_of_notMem e] at b
      push_cast at b
      linarith
    have sub : insert z S ⊆ insert z (insert i S) := insert_subset_insert z (subset_insert _ _)
    have t := ih (fun v hv u hu => sep v (sub hv) u (sub hu))
      (fun m => nz (mem_insert_of_mem m)) (fun j hj => close j (mem_insert_of_mem hj))
    rw [sum_insert e,card_insert_of_notMem e,sum_Icc_succ_top (by omega),mul_add,add_comm]
    apply add_le_add t
    rw [Nat.cast_add,Nat.cast_one,← one_div,div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left d xp.le]

end
end GoldbachReview
