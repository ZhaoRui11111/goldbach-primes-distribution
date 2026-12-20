import CircleEstimates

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

/-- All higher prime powers up to N, with an intentionally redundant grid. -/
def powerGrid (N : ℕ) :=
  ((Icc 1 N.sqrt) ×ˢ (Icc 1 (Nat.log 2 N))).image (fun p => p.1 ^ p.2)

def powerExceptions (N : ℕ) :=
  powerGrid N ∪ (powerGrid N).image (fun p => N-p)

lemma power_mem (hn : n ≤ N) (np : ¬ n.Prime) (nz : Λ n ≠ 0) :
    n ∈ powerGrid N := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp nz)
  have k2 : 2 ≤ k := by
    by_contra h
    rw [show k = 1 by omega, pow_one] at np
    exact np hp
  have ps : p ≤ N.sqrt := Nat.le_sqrt.mpr (by
    rw [← sq]
    exact (pow_le_pow_right₀ hp.one_le k2).trans hn)
  have kl := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left hp.two_le k).trans hn)
  exact mem_image.mpr ⟨(p,k),mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos,ps⟩,
    mem_Icc.mpr ⟨hk,kl⟩⟩,rfl⟩

lemma power_card (hp : 0 < N) (hx : (N:ℝ) ≤ 2*X) :
    ((powerExceptions N).card:ℝ) ≤ 8 * √X * log (2*X) := by
  have pc : (powerExceptions N).card ≤ 2 * (N.sqrt * Nat.log 2 N) := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    rw [← two_mul]
    apply Nat.mul_le_mul_left
    exact card_image_le.trans (by simp)
  have xp : 0 < X := by linarith [Nat.cast_pos (α:=ℝ) |>.mpr hp]
  have h : (N.sqrt:ℝ) ≤ 2 * √X := by
    have s : (N.sqrt:ℝ) * N.sqrt ≤ N := by exact_mod_cast Nat.sqrt_le N
    nlinarith [Real.sqrt_nonneg X,Real.sq_sqrt xp.le]
  have l : (Nat.log 2 N:ℝ) ≤ 2 * log (2*X) := by
    have hu : (2:ℝ)^(Nat.log 2 N) ≤ (N:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
    have r := log_le_log (by positivity) (hu.trans hx)
    rw [log_pow] at r
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)]
  refine (Nat.cast_le (α:=ℝ) |>.mpr pc).trans ?_
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h l (by positivity) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

lemma recover_lambda_bound (hx : (N:ℝ) ≤ 2*X) (hn : n ≤ N) (lg : 0 ≤ log (2*X)) :
    Λ n ≤ log (2*X) := by
  by_cases e : n = 0
  · simpa [e] using lg
  exact ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log (by positivity)
    ((Nat.cast_le.mpr hn).trans hx))

lemma recover_product_bound (hx : (N:ℝ) ≤ 2*X) (hn : n ≤ N) (lg : 0 ≤ log (2*X)) :
    ‖(Λ n:ℂ) * (Λ (N-n):ℂ)‖ ≤ log (2*X)^2 := by
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,sq]
  exact mul_le_mul (recover_lambda_bound hx hn lg)
    (recover_lambda_bound hx (Nat.sub_le _ _) lg) ArithmeticFunction.vonMangoldt_nonneg lg

end
end GoldbachReview
