import ConductorWindow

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


variable {F B A : ℝ} {J Q : ℕ}
def maxSource (X F : ℝ) := ⌊X^(1/2:ℝ)/F⌋₊
def fullWindow (X F B : ℝ) := conductorWindow (maxSource X F) (windowHeight X F B)

lemma source_height (xp : 1 < X) (lg : 1 ≤ log X) (fp : 1 ≤ F) (bp : 0 ≤ B) :
    1 ≤ windowHeight X F B ∧
      (maxSource X F:ℝ)^2 * windowHeight X F B ≤ X*(2*log X^B) := by
  have x : 0 < X := by linarith
  have y : 0 < F := by linarith
  have p : 1 ≤ log X^B := one_le_rpow lg bp
  have lp : 1 ≤ F*log X^B := one_le_mul_of_one_le_of_one_le fp p
  have u : (windowHeight X F B:ℝ) ≤ 2*(F*log X^B) :=
    (Nat.ceil_lt_add_one (zero_le_one.trans lp)).le.trans (by linarith)
  have h := Nat.floor_le (by positivity : 0 ≤ X^(1/2:ℝ)/F)
  have w : (maxSource X F:ℝ)*F ≤ X^(1/2:ℝ) := (le_div_iff₀ y).mp h
  have sqr := pow_le_pow_left₀ (by positivity) w 2
  rw [← Real.sqrt_eq_rpow,sq_sqrt x.le] at sqr
  have j : 1 ≤ (windowHeight X F B:ℝ) := lp.trans (Nat.le_ceil _)
  have m : 0 < log X := by linarith
  refine ⟨by exact_mod_cast j,?_⟩
  calc
    _ ≤ (maxSource X F:ℝ)^2*(2*(F*log X^B)) := mul_le_mul_of_nonneg_left u (sq_nonneg _)
    _ = ((maxSource X F:ℝ)^2*F)*(2*log X^B) := by ring
    _ ≤ X*(2*log X^B) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [mul_pow] at sqr
      exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : F ≤ F^2) (sq_nonneg _)) sqr

theorem window_count (xp : 1 < X) (lg : 1 ≤ log X) (fp : 1 ≤ F) (bp : 0 ≤ B) :
    ((fullWindow X F B).card:ℝ) ≤ X*(6*log X^B) := by
  obtain ⟨j,h⟩ := source_height xp lg fp bp
  have t : (1:ℝ) ≤ windowHeight X F B := by exact_mod_cast j
  refine (Nat.cast_le.mpr (conductor_count (maxSource X F) (windowHeight X F B))).trans ?_
  push_cast
  linarith [mul_le_mul_of_nonneg_left t (sq_nonneg (maxSource X F:ℝ))]

lemma active_last (hs : s.card ≤ 10) (act : Active s k X η) (x : 0 < X) :
    (lastIndex s k:ℝ) ≤ 8388608*X := by
  linarith [last_scale hs k,act.2]

def meanLoss (X : ℝ) :=
  (1+2*log X)^20 * (1+2*log X)^(2^20-1:ℕ)

lemma meanLoss_nonneg (xp : 1 < X) : 0 ≤ meanLoss X := by
  have l := log_pos xp
  unfold meanLoss
  positivity

lemma divisor_loss_le (N : ℕ) (_x : 1 < X) (np : 0 < N) (u : (N:ℝ) ≤ X^2) :
    divisorLoss (1+2*log X) N ≤ meanLoss X := by
  have p : 0 < (N:ℝ) := by positivity
  have g := log_le_log p u
  rw [log_pow,Nat.cast_ofNat] at g
  unfold divisorLoss meanLoss
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith [log_natCast_nonneg N]) (by linarith) _) (by positivity)

lemma active_common_mass (hs : s.card ≤ 10) (act : Active s k X η)
    (a : LogBudget X A) (ax : A ≤ X) (x : 8388608 ≤ X)
    (kind : ∀ i ∈ s, InputKind (muCut X) (f i)) (c : Cutoff) :
    lineMass (commonCoeffs s k f c) (lastIndex s k) ≤ 8388608*X*meanLoss X := by
  have xp : 0 < X := by linarith
  have h := active_last hs act xp
  have u := h.trans ((mul_le_mul_of_nonneg_right x xp.le).trans_eq (sq X).symm)
  have p : 0 < lastIndex s k := (first_pos _ _).trans_le (endpoints s k)
  have t := inputFactors (k:=k) 1 c a hs kind (fun _ hi => box_lengths a ax
    (act.2.trans (mul_le_mul_of_nonneg_right (by linarith [a.big]) xp.le)) hi)
  exact (common_mass t (Subset.refl _) _).trans ((mul_le_mul_of_nonneg_left
    (divisor_loss_le _ a.scale p u) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right h (meanLoss_nonneg a.scale)))

end
end GoldbachReview
