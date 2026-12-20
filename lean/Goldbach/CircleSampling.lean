import CircleParseval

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


def primeLine (X : ℝ) (n : ℕ) := (ArithmeticFunction.vonMangoldt n:ℂ) / (X:ℂ)
def primeWave (X x : ℝ) :=
  harmonicSum (Ioc 0 ⌊2*X⌋₊) (fun n : ℕ => (n:ℤ)) (primeLine X) x

variable {X : ℝ}

lemma primeWave_eq (X x : ℝ) :
    primeWave X x = (∑ n ∈ Icc 1 ⌊2*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
      e (n*x)) / (X:ℂ) := by
  rw [primeWave,harmonicSum,sum_div]
  have l : Ioc 0 ⌊2*X⌋₊ = Icc 1 ⌊2*X⌋₊ := by ext n; simp only [mem_Ioc,mem_Icc]; omega
  rw [l]
  refine sum_congr rfl fun n _ => ?_
  simp only [primeLine,Int.cast_natCast]
  ring

theorem prime_mass (x : 1 ≤ X) :
    (∑ n ∈ Ioc 0 ⌊2*X⌋₊, ‖primeLine X n‖^2) ≤ 2*log (2*X)^2 / X := by
  have p : 0 < X := by linarith
  have u := Nat.floor_le (by positivity : 0 ≤ 2*X)
  calc
    _ ≤ ∑ _n ∈ Ioc 0 ⌊2*X⌋₊, (log (2*X) / X)^2 := by
      refine sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      obtain ⟨l,h⟩ := mem_Ioc.mp hn
      rw [primeLine,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos p]
      exact div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
        (log_le_log (by positivity) ((Nat.cast_le.mpr h).trans u))) p.le
    _ ≤ 2*X*(log (2*X)/X)^2 := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
      exact mul_le_mul_of_nonneg_right u (sq_nonneg _)
    _ = _ := by field_simp

lemma prime_twist (X x t : ℝ) :
    primeWave X (x+t) = trigPoly (fun n => primeLine X n * e (n*x)) 0 ⌊2*X⌋₊ t := by
  simp only [primeWave,harmonicSum,trigPoly,zero_add,Int.cast_natCast,mul_add,e_add]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm t,mul_assoc]

def fareyMass (Q : ℕ) (P : ℝ → ℂ) (x : ℝ) :=
  ∑ q ∈ Icc 1 Q, ∑ a ∈ range q with a.Coprime q, ‖P (x + a/(q:ℝ))‖^2

theorem translation_mass (x : 1 ≤ X) (t : ℝ) (Q : ℕ) :
    fareyMass Q (primeWave X) t ≤ (2*X+(Q:ℝ)^2) * (2*log (2*X)^2/X) := by
  have p : 0 < X := by linarith
  have h := farey_large_sieve_add_sq (fun n => primeLine X n * e (n*t)) 0 ⌊2*X⌋₊ Q
  simp only [norm_mul,norm_e,mul_one,zero_add] at h
  unfold fareyMass
  simp_rw [prime_twist X t]
  exact h.trans (mul_le_mul (add_le_add_left (Nat.floor_le (by positivity)) _)
    (prime_mass x) (by positivity) (by positivity))

theorem sampling5 (x : 1 ≤ X) (t : ℝ) {Q : ℕ} (q : (Q:ℝ)^2 ≤ X) :
    X*(∫ y in (0:ℝ)..1, ‖primeWave X y‖^2) + fareyMass Q (primeWave X) t ≤
      8*log (2*X)^2 := by
  have p : 0 < X := by linarith
  have m := harmonic_parseval (Ioc 0 ⌊2*X⌋₊)
    (freq:=fun n : ℕ => (n:ℤ)) Nat.cast_injective (primeLine X) 0
  rw [zero_add] at m
  unfold primeWave
  rw [m]
  refine (add_le_add (mul_le_mul_of_nonneg_left (prime_mass x) p.le)
    (translation_mass x t Q)).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith : 2*X+(Q:ℝ)^2 ≤ 3*X) (by positivity))).trans_eq ?_
  field_simp
  ring

end
end GoldbachReview
