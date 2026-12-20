import RecoverPowers
import FejerBasic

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


open scoped ArithmeticFunction.vonMangoldt
variable {X A b θ P B D : ℝ} {N q a R n : ℕ} {I : Set ℝ}

def weightedColumn (N q a : ℕ) (f : ℝ → ℂ) :=
  ∑ n ∈ Icc 1 N with n ≡ a [MOD q], (Λ n:ℂ) * (Λ (N-n):ℂ) * f n

def sharpColumn (N q a : ℕ) (I : Set ℝ) :=
  weightedColumn N q a (I.indicator (fun _ => (1:ℂ)))

lemma recover_rep (N q a : ℕ) (I : Set ℝ) :
    (repOne N q a I:ℂ) = ∑ n ∈ Icc 1 N with n ≡ a [MOD q],
      if n.Prime ∧ (N-n).Prime then
        (Λ n:ℂ) * (Λ (N-n):ℂ) * I.indicator (fun _ => (1:ℂ)) (n:ℝ) else 0 := by
  rw [repOne,Complex.ofReal_sum,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n.Prime ∧ (N-n).Prime
  · simp only [h.1,h.2,true_and,primeWeight,ArithmeticFunction.vonMangoldt_apply_prime h.1,
      ArithmeticFunction.vonMangoldt_apply_prime h.2]
    by_cases m : n ≡ a [MOD q] <;> by_cases i : (n:ℝ) ∈ I <;> simp [m,i]
  · simp [h,← and_assoc]

/-- Remove both prime-power errors simultaneously, uniformly in the interval and class. -/
theorem recover_prime_power (hp : 0 < N) (hx : (N:ℝ) ≤ 2*X) (lg : 0 ≤ log (2*X))
    (q a : ℕ) (I : Set ℝ) :
    ‖(repOne N q a I:ℂ) - sharpColumn N q a I‖ ≤ 8 * √X * log (2*X)^3 := by
  rw [recover_rep,sharpColumn,weightedColumn,← sum_sub_distrib]
  let S := (Icc 1 N).filter fun n => n ≡ a [MOD q]
  let H := powerExceptions N
  have hc : (S ∩ H).card ≤ (powerExceptions N).card := card_le_card inter_subset_right
  refine le_trans (b := ∑ n ∈ S, if n ∈ H then log (2*X)^2 else 0) ?_ ?_
  · apply norm_sum_le_of_le
    intro n hn
    have le := (mem_Icc.mp (mem_filter.mp hn).1).2
    by_cases pr : n.Prime ∧ (N-n).Prime
    · rw [ite_eq_left pr, sub_self,norm_zero]; split <;> positivity
    rw [ite_eq_right pr,zero_sub,norm_neg]
    by_cases z : Λ n = 0
    · rw [z,Complex.ofReal_zero,zero_mul,zero_mul,norm_zero]; split <;> positivity
    by_cases t : Λ (N-n) = 0
    · rw [t,Complex.ofReal_zero,mul_zero,zero_mul,norm_zero]; split <;> positivity
    have bad : n ∈ H := by
      apply mem_union.mpr
      by_cases p : n.Prime
      · exact Or.inr (mem_image.mpr ⟨N-n,power_mem (Nat.sub_le _ _) (fun pn => pr ⟨p,pn⟩) t,
          Nat.sub_sub_self le⟩)
      · exact Or.inl (power_mem le p z)
    rw [ite_eq_left bad]
    by_cases ni : (n:ℝ) ∈ I
    · simpa [ni] using recover_product_bound hx le lg
    simp [ni,sq_nonneg]
  · rw [← sum_filter,show S.filter (fun n => n ∈ H) = S ∩ H by ext; simp,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (power_card hp hx))
      (sq_nonneg _)).trans_eq (by ring)

lemma recover_approx (hx : (N:ℝ) ≤ 2*X) (lg : 0 ≤ log (2*X))
    {f : ℝ → ℂ} {E : ℝ}
    (he : ∑ n ∈ Icc 1 N with n ≡ a [MOD q],
      ‖f n - I.indicator (fun _ => (1:ℂ)) (n:ℝ)‖ ≤ E) :
    ‖sharpColumn N q a I - weightedColumn N q a f‖ ≤ log (2*X)^2 * E := by
  rw [norm_sub_rev,sharpColumn,weightedColumn,weightedColumn,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun n hn => ?_
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (recover_product_bound hx (mem_Icc.mp
    (mem_filter.mp hn).1).2 lg) (norm_nonneg _)

end
end GoldbachReview
