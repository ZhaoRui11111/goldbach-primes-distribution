import TailFold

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



variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}


lemma tail_prime_input (xp : 0 < X) {n : ℕ} (m : n ∈ Icc 1 ⌊2*X⌋₊) :
    ‖(ArithmeticFunction.vonMangoldt n:ℂ)‖ ≤ 2*X ∧ (n:ℝ) ≤ 2*X := by
  obtain ⟨l,r⟩ := mem_Icc.mp m
  have b : (n:ℝ) ≤ 2*X := (Nat.cast_le.mpr r).trans (Nat.floor_le (by positivity))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact ⟨ArithmeticFunction.vonMangoldt_le_log.trans
    ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)),b⟩

lemma tail_prime (xp : 0 < X) (x : ℝ) : ‖primeWave X x‖ ≤ 4*X := by
  rw [primeWave_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp,div_le_iff₀ xp]
  refine (norm_sum_le ..).trans ?_
  have p (n : ℕ) (m : n ∈ Icc 1 ⌊2*X⌋₊) :
      ‖(ArithmeticFunction.vonMangoldt n:ℂ)*e (n*x)‖ ≤ 2*X := by
    rw [norm_mul,norm_e,mul_one]
    exact (tail_prime_input xp m).1
  refine (sum_le_sum p).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ 2*X))
    (by positivity : 0 ≤ 2*X)).trans_eq ?_
  ring

lemma TailScale.prime_lip (h : TailScale X B) (xy : x ≤ y) :
    |‖primeWave X x‖ - ‖primeWave X y‖| ≤ 3*X^8*(y-x) := by
  have xp := h.pos
  have yp := sub_nonneg.mpr xy
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [primeWave_eq,primeWave_eq,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos xp,div_le_iff₀ xp]
  have c : ((Icc 1 ⌊2*X⌋₊).card:ℝ) ≤ 2*X := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  refine (tail_sum _ _ _ c (by positivity :
    0 ≤ 2*X*(2*π*(2*X)*(y-x))) ?_).trans ?_
  · intro n m
    rw [← mul_sub,norm_mul]
    obtain ⟨a,b⟩ := tail_prime_input xp m
    refine mul_le_mul a ((tail_wave _ x y).trans ?_) (norm_nonneg _) (by positivity)
    rw [Nat.abs_cast,abs_sub_comm,abs_of_nonneg yp]
    gcongr
  · have p : 16*π ≤ 3*X^6 := by
      have v := le_self_pow₀ h.scale.le (show (6:ℕ) ≠ 0 by decide)
      linarith [pi_lt_four,h.large]
    refine (show 2*X*(2*X*(2*π*(2*X)*(y-x))) =
      16*π*(X^3*(y-x)) by ring).le.trans ?_
    exact (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ X^3*(y-x))).trans_eq (by ring)

end
end GoldbachReview
