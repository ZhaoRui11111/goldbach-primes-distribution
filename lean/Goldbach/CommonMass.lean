import SparseSieve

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
open scoped ArithmeticFunction.zeta

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

variable {q N : ℕ}


variable {C : ℝ}

lemma piece_all (p : Factors 1 s (packets c f k) (lengths k) C)
    {i : ℕ} (hi : i ∈ s) (n : ℕ) : ‖(c.piece (f i) (k i) n:ℂ)‖ ≤ C := by
  rw [← c.packet_exact]
  split
  · rename_i h
    exact p.coeff i hi n h
  · rw [norm_zero]
    exact zero_le_one.trans p.c1

lemma common_majorant (p : Factors 1 s (packets c f k) (lengths k) C) {t : Finset ℕ}
    (sub : t ⊆ s) (hn : 0 < n) :
    ‖commonCoeffs t k f c n‖ ≤ (C*tau n)^t.card := by
  have cp : 0 ≤ C := zero_le_one.trans p.c1
  induction t using Finset.induction_on generalizing n with
  | empty =>
    simp only [commonCoeffs,boxArith,prod_empty,card_empty,pow_zero,ArithmeticFunction.one_apply]
    split <;> simp
  | @insert i t hi ih =>
    have m := sub (mem_insert_self i t)
    have st := (subset_insert i t).trans sub
    rw [commonCoeffs,boxArith,prod_insert hi,ArithmeticFunction.mul_apply,
      Complex.ofReal_sum,card_insert_of_notMem hi,pow_succ]
    calc
      _ ≤ ∑ _x ∈ n.divisorsAntidiagonal, C*(C*tau n)^t.card := by
        refine norm_sum_le_of_le _ fun x hx => ?_
        have e := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have dv : x.2 ∣ n := ⟨x.1,by rw [mul_comm,e]⟩
        have b : 0 < x.2 := Nat.pos_of_dvd_of_pos dv hn
        have h := (ih st b).trans (pow_le_pow_left₀
          (mul_nonneg cp (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left (tau_mono dv hn) cp) _)
        rw [Complex.ofReal_mul,norm_mul]
        exact mul_le_mul (piece_all p m _) h (norm_nonneg _) cp
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,← Nat.map_div_left_divisors,card_map]
        unfold tau
        ring

def divisorLoss (C : ℝ) (N : ℕ) := C^20*(1+log N)^(2^20-1:ℕ)

theorem common_mass (p : Factors 1 s (packets c f k) (lengths k) C)
    {t : Finset ℕ} (sub : t ⊆ s) (N : ℕ) :
    lineMass (commonCoeffs t k f c) N ≤ (N:ℝ)*divisorLoss C N := by
  have small := (card_le_card sub).trans p.small
  have h := LixiangAnalyticNumberTheory.DivisorProblems.sum_card_divisors_pow_le 20 N
  calc
    _ ≤ ∑ n ∈ Icc 1 N, C^20*(tau n)^20 := by
      refine sum_le_sum fun n hn => ?_
      have nz : 0 < n := (mem_Icc.mp hn).1
      have d : 1 ≤ tau n := by
        have r : 1 ≤ n.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr nz.ne'⟩
        unfold tau; exact_mod_cast r
      have u := (common_majorant p sub nz).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le p.c1 d) small)
      exact (pow_le_pow_left₀ (norm_nonneg _) u 2).trans_eq (by rw [← pow_mul,mul_pow])
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C^20)).trans_eq ?_
      exact mul_left_comm _ _ _

end
end GoldbachReview
