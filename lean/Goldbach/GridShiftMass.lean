import GridShiftNear
import GridShiftHarmonic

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

def gridMass (q : ℕ) (X x : ℝ) (p : ℕ × ℕ) (y : ℝ) :=
  (tau p.1)⁻¹ * ((q:ℝ)*(1+X*|x-y|))⁻¹

lemma grid_card (S : Finset (ℕ × ℕ)) (h : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1)
    (Qp : 0 < Q) : (S.card:ℝ) ≤ Q^2 := by
  have e : S ⊆ Icc 1 ⌊Q⌋₊ ×ˢ range ⌊Q⌋₊ := by
    intro p hp
    obtain ⟨l,r,b⟩ := h p hp
    have t := (Nat.le_floor_iff Qp.le).mpr r
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨l,t⟩,mem_range.mpr (b.trans_le t)⟩
  refine (Nat.cast_le.mpr (card_le_card e)).trans ?_
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range,Nat.cast_mul,sq]
  exact mul_self_le_mul_self (by positivity) (Nat.floor_le Qp.le)

lemma grid_fiber_weight (qp : 0 < q) (xp : 0 < X) (tp : 0 < T)
    (gp : 0 < g) (S : Finset (ℕ × ℕ)) (h : ∀ p ∈ S,
      GridLine q g Q p y ∧ x ∈ minorAway p.1 T (T/(2*X))) :
    (∑ p ∈ S, gridMass q X x p y) ≤ 4/(tau q*√T) ∧
      (∑ p ∈ S, gridMass q X x p y) ≤ (g:ℝ)/q * (1+X*|x-y|)⁻¹ := by
  have c : (S.card:ℝ) ≤ g := Nat.cast_le.mpr (grid_multiplicity qp S (fun p hp => (h p hp).1))
  have tq := grid_tau_pos qp
  constructor
  · refine (sum_le_sum (s:=S) (fun p hp => (h p hp).1.near_weight qp xp tp
      (h p hp).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    field_simp
  · have w (p : ℕ × ℕ) (hp : p ∈ S) :
        gridMass q X x p y ≤ ((q:ℝ)*(1+X*|x-y|))⁻¹ :=
      mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
        (tau_ge_one_major (h _ hp).1.dp))
    refine (sum_le_sum w).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    rw [mul_inv,div_eq_mul_inv,mul_assoc]

end
end GoldbachReview
