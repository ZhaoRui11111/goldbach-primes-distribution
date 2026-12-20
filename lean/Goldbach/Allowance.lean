import Subproducts


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

open Filter

/-- Uniform numerical bounds shared by every box at scale X. -/
structure Allowance (X A : ℝ) : Prop where
  scale : 1 < X
  big : 2^30 ≤ A
  budget : 1024*A ≤ X
  logs : 16*(1+log X) ≤ A
  divisors : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ X^2 → tau n ≤ A

variable {X A C N : ℝ}

/-- No unquantified subpower estimate is needed for the divisor cutoff. -/
theorem eventuallyAllowance {δ : ℝ} (hd : 0 < δ) (du : δ ≤ 1/2) :
    ∀ᶠ X : ℝ in atTop, Allowance X (X^δ) := by
  obtain ⟨D,_,hD⟩ := divisorCutoff (by linarith : 0 < δ/4)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (2^30:ℝ)),
    (tendsto_rpow_atTop (by linarith : 0 < 1-δ)).eventually (eventually_ge_atTop (1024:ℝ)),
    (tendsto_rpow_atTop (by linarith : 0 < δ/2)).eventually (eventually_ge_atTop D),
    (isLittleO_log_rpow_atTop hd).bound (show (0:ℝ)<1/32 by norm_num)]
    with X x a b d c
  have xp : 0 < X := by linarith
  change 2^30 ≤ X^δ at a
  change 1024 ≤ X^(1-δ) at b
  change D ≤ X^(δ/2) at d
  simp only [Real.norm_eq_abs, abs_of_pos (log_pos x), abs_of_pos (rpow_pos_of_pos xp δ)] at c
  refine ⟨x, a, ?_, by linarith, ?_⟩
  · calc
      _ ≤ X^(1-δ)*X^δ := mul_le_mul_of_nonneg_right b (by positivity)
      _ = X := by rw [← rpow_add xp, sub_add_cancel, rpow_one]
  · intro n hn hu
    have H := (hD (X^2) (by nlinarith)).2 n hn hu
    refine H.trans ?_
    calc
      _ ≤ X^(δ/2)*(X^2)^(δ/4) := mul_le_mul_of_nonneg_right d (by positivity)
      _ = X^δ := by
        rw [← rpow_natCast_mul xp.le, ← rpow_add xp]
        push_cast
        congr 1
        ring

lemma Allowance.one (b : Allowance X A) : 1 ≤ A := by linarith [b.big]

/-- Unlike Allowance, these bounds can all hold for a fixed power of
    1 + log X. A single fourth moment needs no pointwise divisor bound. -/
structure LogBudget (X A : ℝ) : Prop where
  scale : 1 < X
  big : 2^30 ≤ A
  logs : 16*(1+log X) ≤ A

lemma Allowance.logsOnly (b : Allowance X A) : LogBudget X A := ⟨b.scale,b.big,b.logs⟩

lemma LogBudget.one (b : LogBudget X A) : 1 ≤ A := by linarith [b.big]

lemma LogBudget.levels (b : LogBudget X A) (n1 : 1 ≤ N) (nu : N ≤ X^2) :
    (Nat.log 2 ⌊N⌋₊:ℝ)+1 ≤ A := by
  have hp := (Nat.one_le_floor_iff N).mpr n1
  have g : (2:ℝ)^Nat.log 2 ⌊N⌋₊ ≤ X^2 := by
    refine le_trans ?_ ((Nat.floor_le (by linarith : 0 ≤ N)).trans nu)
    exact_mod_cast Nat.pow_log_le_self 2 (show ⌊N⌋₊ ≠ 0 by omega)
  have t := log_le_log (by positivity) g
  rw [log_pow, log_pow] at t
  push_cast at t
  have nt : 0 ≤ (Nat.log 2 ⌊N⌋₊:ℝ) := Nat.cast_nonneg _
  nlinarith [log_two_gt_d9, b.logs, log_pos b.scale]

lemma LogBudget.logSquare (b : LogBudget X A) {M : ℝ} (m : 1 ≤ M) (u : M ≤ X^2) :
    1+log (4*M^2) ≤ A := by
  have l := log_le_log (by linarith : 0 < M) u
  rw [log_pow] at l
  rw [log_mul (by norm_num) (by positivity), log_pow]
  push_cast at l ⊢
  linarith [b.logs, log_pos b.scale, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

lemma Allowance.price_le (b : Allowance X A) (n1 : 1 ≤ N) (nu : N ≤ X^2)
    (cp : 0 ≤ C) (cu : C ≤ A) : price N C A ≤ A^100 := by
  have a : 0 < A := by linarith [b.one]
  have h := b.logsOnly.levels n1 nu
  calc
    _ = 2^28 * ((Nat.log 2 ⌊N⌋₊:ℝ)+1) * (C*A)^20 := by unfold price; ring
    _ ≤ A*A*(A*A)^20 := by
      have c : (2:ℝ)^28 ≤ A := by linarith [b.big]
      exact mul_le_mul (mul_le_mul c h (by positivity) a.le)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right cu a.le) 20)
        (by positivity) (by positivity)
    _ = A^42 := by ring
    _ ≤ _ := pow_le_pow_right₀ b.one (by decide)

variable {ι : Type*} {s : Finset ι} {p : ι → Poly} {m : ι → ℝ} {q : ℕ}

lemma Factors.size (f : Factors q s p m C) (b : Allowance X A)
    (w : (∏ i ∈ s, m i) ≤ A*X) :
    1 ≤ cap m s ∧ cap m s ≤ X^2 ∧ ∀ i ∈ s, m i ≤ X^2 := by
  have xp : 0 < X := by linarith [b.scale]
  have u : cap m s ≤ X^2 := by
    calc
      _ ≤ 2^10*(A*X) := mul_le_mul_of_nonneg_left w (by norm_num)
      _ = 1024*A*X := by ring
      _ ≤ X^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right b.budget xp.le
  have t := f.cap_le (empty_subset s)
  refine ⟨by simpa using t, u, ?_⟩
  intro i hi
  have v := (f.cap_le (singleton_subset_iff.mpr hi)).trans u
  simp only [card_singleton, pow_one, prod_singleton] at v
  linarith [f.m1 i hi]

end
end GoldbachReview
