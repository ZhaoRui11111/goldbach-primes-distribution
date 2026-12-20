import GaussExpansion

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

variable {N : ℕ}

lemma bad_prime_power_dvd (u : n ≤ N) (h : ¬ n.Coprime q)
    (p : ArithmeticFunction.vonMangoldt n ≠ 0) :
    n ∈ (q^(Nat.log 2 N)).divisors := by
  obtain ⟨r,k,rp,_,rfl⟩ := (isPrimePow_nat_iff n).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp p)
  have d : r ∣ q := rp.dvd_iff_not_coprime.mpr (fun c => h (c.pow_left k))
  have t : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left rp.two_le k).trans u)
  exact Nat.mem_divisors.mpr
    ⟨(pow_dvd_pow_of_dvd d k).trans (pow_dvd_pow q t),pow_ne_zero _ (NeZero.ne q)⟩

/-- Only prime-power indices contribute. All bad ones divide one common
    integer, so the exact divisor sum of Λ bounds their total weight. -/
theorem nonunit_mass (q N : ℕ) [NeZero q] :
    (∑ n ∈ Icc 1 N with ¬ n.Coprime q, ArithmeticFunction.vonMangoldt n) ≤
      (Nat.log 2 N:ℝ) * log q := by
  let S := (Icc 1 N).filter fun n => ¬ n.Coprime q
  let T := S.filter fun n => ArithmeticFunction.vonMangoldt n ≠ 0
  have sub : T ⊆ (q^(Nat.log 2 N)).divisors := by
    intro n hn
    obtain ⟨m,p⟩ := mem_filter.mp hn
    obtain ⟨u,h⟩ := mem_filter.mp m
    exact bad_prime_power_dvd (mem_Icc.mp u).2 h p
  calc
    _ = ∑ n ∈ T, ArithmeticFunction.vonMangoldt n :=
      (sum_filter_of_ne (s:=S) (fun _ _ nz => nz)).symm
    _ ≤ ∑ n ∈ (q^(Nat.log 2 N)).divisors, ArithmeticFunction.vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = _ := by rw [ArithmeticFunction.vonMangoldt_sum,Nat.cast_pow,log_pow]

lemma log2_bound {X : ℝ} (xp : 1 ≤ X) :
    (Nat.log 2 ⌊3*X⌋₊:ℝ) ≤ 4*(1+log X) := by
  have p : 0 < X := by linarith
  have y : ⌊3*X⌋₊ ≠ 0 := Nat.ne_of_gt ((Nat.one_le_floor_iff _).mpr (by linarith))
  have h : (2:ℝ)^Nat.log 2 ⌊3*X⌋₊ ≤ 3*X := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast Nat.pow_log_le_self 2 y
  have l := log_le_log (by positivity) h
  rw [log_pow,log_mul (by norm_num) p.ne'] at l
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),log_two_gt_d9,log_nonneg xp,
    Nat.cast_nonneg (α:=ℝ) (Nat.log 2 ⌊3*X⌋₊)]

theorem gauss_nonunit_error (ha : a.Coprime q) (N : ℕ) (w : ℕ → ℂ)
    (u : ∀ n ∈ Icc 1 N, ‖w n‖ ≤ 1) :
    ‖(∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n:ℂ) *
        (e ((a:ℝ)*n/q) * w n)) -
      ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n:ℂ) * (arcValue q a n * w n)‖ ≤
      ((Nat.log 2 N:ℝ)*log q) * (1+√(q:ℝ)) := by
  rw [← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (nonunit_mass q N) (by positivity))
  rw [sum_filter,sum_mul]
  apply norm_sum_le_of_le
  intro n hn
  by_cases h : n.Coprime q
  · rw [arcValue_unit ha h,sub_self,norm_zero,ite_eq_right (not_not.mpr h),zero_mul]
  rw [ite_eq_left h,← mul_sub,← sub_mul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
  refine (mul_le_of_le_one_right (norm_nonneg _) (u n hn)).trans ?_
  exact (norm_sub_le _ _).trans (add_le_add (norm_e _).le (arcValue_bound q a n))

end
end GoldbachReview
