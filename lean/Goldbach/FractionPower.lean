import BoxMeanSquare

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
  {c : Cutoff} {X η F B D A σ V U L M : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}


def quota (X : ℝ) (s : Finset ℕ) (v : ℕ → ℝ) := X^2/(∏ i ∈ s, v i)^2
def partCost (H U : ℝ) := min (H^2) (H*U)
def qualifies (s : Finset ℕ) (k : ℕ → ℕ) (v : ℕ → ℝ) (H X σ : ℝ) :=
  ∀ i ∈ s, v i^2 / lengths k i * partCost H (quota X s v) *
    quota X s v ^ (1/32:ℝ) ≤ X^(1-σ)

lemma fraction_point {x : ℝ} (xp : 0 ≤ x) (up : 0 < U) (l : 1 ≤ x^2*U) :
    x^(31/16:ℝ) ≤ U^(1/32:ℝ)*x^2 := by
  have h := one_le_rpow l (by norm_num : (0:ℝ) ≤ 1/32)
  rw [mul_rpow (sq_nonneg _) up.le,← rpow_natCast_mul xp] at h
  refine (le_mul_of_one_le_left (by positivity : 0 ≤ x^(31/16:ℝ)) h).trans_eq ?_
  rw [mul_comm (x ^ _),mul_assoc,← rpow_add_of_nonneg xp (by norm_num) (by norm_num)]
  norm_num

lemma quota_pos (xp : 0 < X) (vp : ∀ i ∈ s, 0 < v i) : 0 < quota X s v := by
  have p := prod_pos vp
  unfold quota
  positivity

/-- When U >= 1, some omitted-factor length has the required saving.
    Multiplying all trial inequalities avoids choices of real k-th roots. -/
lemma small_ratio (xp : 0 < X) (ne : s.Nonempty) (hs : s.card ≤ 10)
    (vp : ∀ i ∈ s, 0 < v i) (up : 1 ≤ quota X s v)
    (act : Active s k X η) :
    ∃ i ∈ s, v i^2 * volumeScale (s.erase i) k ^ 2 * quota X s v ^ (1/32:ℝ) ≤
      3072^2 * X^2 := by
  let P := volumeScale s k
  let T := quota X s v ^ (1/32:ℝ)
  let Y := ∏ i ∈ s, v i
  have pp : 0 < P := zero_lt_one.trans_le (volume_one _ _)
  have yp : 0 < Y := prod_pos vp
  have top : T^s.card ≤ quota X s v := by
    unfold T
    rw [← rpow_mul_natCast (zero_le_one.trans up)]
    have l : (s.card:ℝ) ≤ 10 := by exact_mod_cast hs
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le up
      (show (1/32:ℝ)*s.card ≤ 1 by linarith)
  have t₁ : Y^2*T^s.card ≤ X^2 := by
    refine (mul_le_mul_of_nonneg_left top (sq_nonneg _)).trans_eq ?_
    change Y^2*(X^2/Y^2) = _
    field_simp
  obtain ⟨m,cm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ne).ne'
  have t₂ : (P^2)^s.card*X^2 ≤ (3072^2*X^2)^s.card*P^2 := by
    have p : P^2 ≤ 3072^2 * X^2 :=
      (pow_le_pow_left₀ pp.le act.2 2).trans_eq (mul_pow ..)
    rw [cm,pow_succ (P^2) m,pow_succ (3072^2*X^2) m]
    calc
      _ ≤ (3072^2*X^2)^m*P^2*X^2 := by gcongr
      _ = (3072^2*X^2)^m*X^2*P^2 := by ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg X]
  by_contra! bad
  have lt : (∏ i ∈ s, (3072^2*X^2)*lengths k i^2) <
      ∏ i ∈ s, v i^2*P^2*T := by
    refine prod_lt_prod_of_nonempty₀ ?_ ?_ ne
    · intro i _
      unfold lengths
      positivity
    intro i hi
    have t : P = lengths k i * volumeScale (s.erase i) k := (mul_prod_erase _ _ hi).symm
    rw [t]
    have z := mul_lt_mul_of_pos_right (bad i hi) (by unfold lengths; positivity : 0 < lengths k i^2)
    unfold T
    linarith
  simp only [prod_mul_distrib,prod_const,prod_pow] at lt
  rw [← mul_pow] at lt
  change (3072^2*X^2)^s.card*P^2 < Y^2*(P^2)^s.card*T^s.card at lt
  linarith only [lt,t₂,mul_le_mul_of_nonneg_left t₁ (by positivity : 0 ≤ (P^2)^s.card)]

end
end GoldbachReview
