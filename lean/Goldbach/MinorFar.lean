import MinorComplete

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open MeasureTheory

open Filter


variable {X G B σ ρ ε θ : ℝ} {U : ℝ → ℝ}

def FarDecay (X : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ k : ℤ, X^(40:ℕ) < (k.natAbs:ℝ) → ‖minorCoeff U k‖ ≤ X^(10:ℕ) / (k.natAbs:ℝ)

lemma minor_far_sum (xp : 2 ≤ X) (S : Finset ℤ)
    (hs : ∀ k ∈ S, X^(40:ℕ) < (k.natAbs:ℝ)) :
    (∑ k ∈ S, 1/(k.natAbs:ℝ)^2) ≤ 4/X^(40:ℕ) := by
  let J := ⌊X^(40:ℕ)⌋₊
  have x : 1 ≤ X := by linarith
  have l : 2 ≤ X^(40:ℕ) := xp.trans (le_self_pow₀ x (by decide))
  have jp : 1 ≤ J := (Nat.one_le_floor_iff _).mpr (by linarith)
  have b (k : ℤ) (hk : k ∈ S) : J < k.natAbs := by
    exact_mod_cast (Nat.floor_le (by positivity)).trans_lt (hs k hk)
  have m : (∑ k ∈ S, 1/(k.natAbs:ℝ)^2) ≤ 1/(J:ℝ) + 1/(J:ℝ) := by
    rw [← sum_filter_add_sum_filter_not S (fun k => 0 ≤ k)]
    refine add_le_add (arc_inv_one jp _ Int.natAbs ?_
      (fun k hk => b k (mem_filter.mp hk).1)) (arc_inv_one jp _ Int.natAbs ?_
      (fun k hk => b k (mem_filter.mp hk).1))
    all_goals
      intro i hi j hj e
      have a := (mem_filter.mp hi).2
      have c := (mem_filter.mp hj).2
      omega
  refine m.trans ?_
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have j : X^(40:ℕ) < J+1 := Nat.lt_floor_add_one _
  linarith

lemma minor_far (xp : 2 ≤ X) (th : θ ≤ 1/2) (h : FarDecay X U)
    (S : Finset ℤ) (hs : ∀ k ∈ S, X^(40:ℕ) < (k.natAbs:ℝ)) :
    (∑ k ∈ S, minorEnergy X θ U k) ≤ 4 * X^(-18:ℝ) := by
  have p : 0 < X := by linarith
  have d (k : ℤ) : minorDivisor X θ k ≤ X := by
    refine (minor_divisor_count p θ k).trans (le_trans ?_ (grid_scale (by linarith) th))
    rw [sq]
    refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le ..)).trans ?_)
      (by positivity)
    rw [moduli,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ k ∈ S, X^(22:ℕ) * (1/(k.natAbs:ℝ)^2) := by
      refine sum_le_sum fun k hk => ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (h k (hs k hk)) 2)
        (d k) (minor_divisor_nn ..) (by positivity)) p.le).trans_eq ?_
      ring
    _ ≤ X^(22:ℕ) * (4/X^(40:ℕ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (minor_far_sum xp S hs) (by positivity)
    _ = _ := by
      rw [rpow_neg p.le,show X^(18:ℝ) = X^(18:ℕ) by norm_cast]
      field_simp


end
end GoldbachReview
