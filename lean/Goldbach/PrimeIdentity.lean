import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview

open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

noncomputable section

def cutMu (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then (μ n : ℝ) else 0, by simp⟩

def remainderMu (U : ℕ) : ArithmeticFunction ℝ :=
  1 - cutMu U * (ζ : ArithmeticFunction ℝ)

lemma remainder_zero (U n : ℕ) (hn : n ≤ U) : remainderMu U n = 0 := by
  have h : (cutMu U * (ζ : ArithmeticFunction ℝ)) n = (1 : ArithmeticFunction ℝ) n := by
    rw [← coe_moebius_mul_coe_zeta, coe_mul_zeta_apply, coe_mul_zeta_apply]
    refine sum_congr rfl fun i hi => ?_
    change (if i ≤ U then (μ i : ℝ) else 0) = (μ i : ℝ)
    exact ite_eq_left (le_trans (Nat.divisor_le hi) hn)
  change (1 : ArithmeticFunction ℝ) n - (cutMu U * (ζ : ArithmeticFunction ℝ)) n = 0
  exact sub_eq_zero.mpr h.symm

lemma convolution_gap {f g : ArithmeticFunction ℝ} {A B n : ℕ}
    (hf : ∀ i < A, f i = 0) (hg : ∀ i < B, g i = 0)
    (hn : n < A*B) : (f*g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx => ?_
  have e := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rcases lt_or_ge x.1 A with u|u
  · rw [hf _ u, zero_mul]
  have v : x.2 < B := by
    by_contra! h
    exact (not_le.mpr hn) ((Nat.mul_le_mul u h).trans_eq e)
  rw [hg _ v, mul_zero]

lemma remainder_power (U r : ℕ) (f : ArithmeticFunction ℝ) :
    ∀ n < (U+1)^r, ((remainderMu U)^r * f) n = 0 := by
  induction r with
  | zero =>
    intro n hn
    rw [pow_zero, one_mul]
    rw [pow_zero] at hn
    have e : n = 0 := by omega
    simp [e]
  | succ r ih =>
    intro n hn
    rw [pow_succ', mul_assoc]
    rw [pow_succ'] at hn
    exact convolution_gap (fun i hi => remainder_zero U i (Nat.le_of_lt_succ hi)) ih hn

/-- The five alternating convolution terms in §3. The integer constants
    act at the identity of the Dirichlet convolution ring. -/
def fiveTerms (U : ℕ) : ArithmeticFunction ℝ :=
  let m := cutMu U
  let z : ArithmeticFunction ℝ := ζ
  (5*m - 10*m^2*z + 10*m^3*z^2 - 5*m^4*z^3 + m^5*z^4) * ArithmeticFunction.log

theorem fiveTerms_exact (U : ℕ) :
    fiveTerms U + (remainderMu U)^5 * ArithmeticFunction.vonMangoldt = ArithmeticFunction.vonMangoldt := by
  unfold fiveTerms remainderMu
  rw [← zeta_mul_vonMangoldt]
  ring

theorem truncatedIdentity {U n : ℕ} (hn : n < (U+1)^5) :
    ArithmeticFunction.vonMangoldt n = fiveTerms U n := by
  have e := DFunLike.congr_fun (fiveTerms_exact U) n
  rw [_root_.add_apply, remainder_power U 5 ArithmeticFunction.vonMangoldt n hn, add_zero] at e
  exact e.symm

/-- The real cutoff in the manuscript, including equality at 3X. -/
theorem heathBrownFive {X : ℝ} (hx : 0 < X) {n : ℕ} (hn : (n:ℝ) ≤ 3*X) :
    ArithmeticFunction.vonMangoldt n = fiveTerms ⌊(3*X)^(1/5:ℝ)⌋₊ n := by
  let u := (3*X)^(1/5:ℝ)
  have eu : u^5 = 3*X := by
    unfold u
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hu : u < (⌊u⌋₊:ℝ)+1 := Nat.lt_floor_add_one u
  have t : (n:ℝ) < ((⌊u⌋₊:ℝ)+1)^5 := by
    rw [← eu] at hn
    exact hn.trans_lt (pow_lt_pow_left₀ hu (by unfold u; positivity) (by decide))
  apply truncatedIdentity
  exact_mod_cast t

end
end GoldbachReview
