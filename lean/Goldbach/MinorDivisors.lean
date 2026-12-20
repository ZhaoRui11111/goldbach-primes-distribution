import MinorReduction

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

/-- The Fourier weight after summing over all numerators, including
    the zero frequency where every positive denominator divides zero. -/
def minorDivisor (X θ : ℝ) (k : ℤ) :=
  ∑ d ∈ moduli X θ with d ∣ k.natAbs, (d:ℝ)/tau d

lemma minor_divisor_nn (X θ : ℝ) (k : ℤ) : 0 ≤ minorDivisor X θ k :=
  sum_nonneg fun _ _ => by unfold tau; positivity

lemma minor_divisor_count (xp : 0 < X) (θ : ℝ) (k : ℤ) :
    minorDivisor X θ k ≤ ((moduli X θ).filter (· ∣ k.natAbs)).card * X^θ := by
  refine (sum_le_card_nsmul _ _ _ (fun d hd => ?_)).trans_eq (nsmul_eq_mul ..)
  obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hd).1
  exact (div_le_self (Nat.cast_nonneg _) (tau_ge_one_major l)).trans
    ((Nat.cast_le.mpr u).trans (Nat.floor_le (by positivity)))

lemma minor_divisor_zero (xp : 0 < X) (θ : ℝ) : minorDivisor X θ 0 ≤ (X^θ)^2 := by
  rw [sq]
  refine (minor_divisor_count xp θ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
  rw [moduli,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

lemma minor_divisor_middle (ep : 0 < ε) (θ : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℤ, k ≠ 0 → (k.natAbs:ℝ) ≤ X^(40:ℕ) →
      minorDivisor X θ k ≤ X^(θ+ε) := by
  filter_upwards [eventually_gt_atTop 0,tau_polynomial ep (by norm_num : (0:ℝ)<40)]
    with X xp h
  intro k kn ku
  have s : (moduli X θ).filter (· ∣ k.natAbs) ⊆ k.natAbs.divisors := by
    exact fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,
      Int.natAbs_ne_zero.mpr kn⟩
  rw [rpow_add xp,mul_comm]
  refine (minor_divisor_count xp θ k).trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card s)).trans (h _ ?_)) (by positivity))
  norm_cast


end
end GoldbachReview
