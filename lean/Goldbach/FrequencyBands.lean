import DualTail


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

variable {q U R : ℕ} [NeZero q] {W : Finset (Sample q)}
  {M A X L : ℝ} {s : ℤ} {F : Sample q → 𝓢(ℝ, ℂ)}

lemma dyadic_sum (f : ℕ → ℂ) (K : ℕ) :
    (∑ k ∈ range K, ∑ n ∈ Ico (2^k) (2*2^k), f n) = ∑ n ∈ Ico 1 (2^K), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, pow_succ']
    exact sum_Ico_consecutive _ (Nat.one_le_pow _ _ (by decide)) (by omega)

lemma dyadic_series {f : ℕ → ℂ} (hf : Summable f) (K : ℕ) :
    (∑' n : ℕ, f (n+1)) =
      (∑ k ∈ range K, ∑ n ∈ Ico (2^k) (2*2^k), f n) +
        (∑' n : ℕ, f (n+2^K)) := by
  have h : 1 ≤ 2^K := Nat.one_le_pow _ _ (by decide)
  rw [dyadic_sum, sum_Ico_eq_sub _ h, sum_range_one]
  have e := hf.sum_add_tsum_nat_add (2^K)
  rw [hf.tsum_eq_zero_add] at e
  exact add_left_cancel (a := f 0) (by rw [← e]; abel)

lemma levels_nat (b : LogBudget X A) {N : ℕ} (n1 : 1 ≤ N) (up : (N:ℝ) ≤ X^2) :
    ((Nat.log 2 N + 1:ℕ):ℝ) ≤ A := by
  simpa using b.levels (show 1 ≤ (N:ℝ) by exact_mod_cast n1) up

/-- Numerical logarithmic costs only. No bound on a divisor function
    is required to apply the moment estimate. -/
structure LogCost (N : ℕ) (A : ℝ) : Prop where
  one : 1 ≤ A
  levels : ((Nat.log 2 N+1:ℕ):ℝ) ≤ A
  square : ∀ r : ℕ, 1 ≤ r → r ≤ N → 1+log (4*(r:ℝ)^2) ≤ A

lemma LogCost.mono {B N : ℕ} (a : LogCost N A) (le : B ≤ N) : LogCost B A := by
  refine ⟨a.one, ?_, fun r hr u => a.square r hr (u.trans le)⟩
  exact le_trans (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right le) 1)) a.levels

lemma LogBudget.logCost (b : LogBudget X A) {N : ℕ} (p : 1 ≤ N) (u : (N:ℝ) ≤ X^2) :
    LogCost N A := by
  exact ⟨b.one, levels_nat b p u, fun r hr h => b.logSquare (by exact_mod_cast hr)
    ((Nat.cast_le.mpr h).trans u)⟩

/-- One side of the Fourier series on one height band. -/
structure Side (W : Finset (Sample q)) (F : Sample q → 𝓢(ℝ, ℂ))
    (s : ℤ) (U : ℕ) (M A L : ℝ) : Prop where
  budget : LogCost (q*U) A
  mp : 1 ≤ M
  up : 1 ≤ U
  long : (q:ℝ)*U ≤ M^2
  lp : 0 ≤ L
  loss : L^4 ≤ A
  sn : s ≠ 0
  ht : Heights W (2*U)
  primitive : ∀ z ∈ W, (ch z).IsPrimitive
  osc : ∀ z ∈ W, Oscillation (F z) z.2 s q U M L

def chunk (F : Sample q → 𝓢(ℝ, ℂ)) (s : ℤ) (R : ℕ) (z : Sample q) :=
  ∑ n ∈ Ico R (2*R), mode z (F z) (s*n)

theorem Side.chunk_bound (b : Side W F s U M A L) (rp : 1 ≤ R)
    (ru : R ≤ q*U) : fourthMass W (chunk F s R) ≤ bandCost M ((q:ℝ)*U) A := by
  have mp : 0 < M := by linarith [b.mp]
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  have hp : 0 < (q:ℝ)*U := by exact_mod_cast Nat.mul_pos qp b.up
  have r : 1 ≤ (R:ℝ) := by exact_mod_cast rp
  have lg := b.budget.square R rp ru
  have lp := b.lp
  let D := envelope M ((q:ℝ)*U) L R
  have d : 0 ≤ D := by unfold D envelope; positivity
  refine le_trans ?_ (block_price b.up rp mp b.long b.loss lg)
  have eq (z : Sample q) (hz : z ∈ W) : chunk F s R z =
      ∑ n ∈ Ico R (2*R), dualCoeff z (F z) s n * conj (phase q n z) :=
    sum_congr rfl fun n _ => mode_signed (b.primitive z hz) s n
  unfold fourthMass
  rw [sum_congr rfl (fun z hz => congrArg (fun a : ℂ => ‖a‖^4) (eq z hz))]
  refine abelFourth rp (by have := b.up; omega) b.ht (fun z => dualCoeff z (F z) s) d ?_ ?_
  · intro z hz n hn
    have u := (mem_Ico.mp hn).1
    exact (dual_bound (b.primitive z hz) (b.osc z hz) (rp.trans u)).trans
      (envelope_anti mp hp lp (by linarith : 0 < (R:ℝ)) (by exact_mod_cast u))
  · intro z hz n hn
    have u := (mem_Ico.mp hn).1
    have un : (R:ℝ) ≤ n := by exact_mod_cast u
    refine (dual_step (b.primitive z hz) (b.osc z hz) (rp.trans u)).trans ?_
    refine (div_le_div_of_nonneg_right (envelope_anti mp hp lp
      (by linarith : 0 < (R:ℝ)) un) (Nat.cast_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left d (by linarith) un

def sideSeries (F : Sample q → 𝓢(ℝ, ℂ)) (s : ℤ) (z : Sample q) :=
  ∑' n : ℕ, mode z (F z) (s*↑(n+1:ℕ))

theorem Side.fourth_bound (b : Side W F s U M A L) :
    fourthMass W (sideSeries F s) ≤ 262144*A^8*M^2*((q:ℝ)*U) := by
  let K := Nat.log 2 (q*U) + 1
  let v (z : Sample q) := ∑ k ∈ range K, chunk F s (2^k) z
  let t (z : Sample q) := ∑' n : ℕ, mode z (F z) (s*↑(n+2^K:ℕ))
  let H := (q:ℝ)*U
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  have pp : 1 ≤ q*U := Nat.mul_pos qp b.up
  have hp : 0 < H := by unfold H; exact_mod_cast pp
  have mp : 0 < M := by linarith [b.mp]
  have a := b.budget.one
  have ap : 0 < A := by linarith
  have ka : (K:ℝ) ≤ A := b.budget.levels
  have hk : q*U ≤ 2^K := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (q*U)).le
  have sm (z : Sample q) (hz : z ∈ W) : sideSeries F s z = v z + t z :=
    dyadic_series (signed_summable (b.primitive z hz) b.sn) K
  have mv : fourthMass W v ≤ 16384*A^8*M^2*H := by
    have d (k : ℕ) (h : k ∈ range K) :
        fourthMass W (chunk F s (2^k)) ≤ bandCost M H A := by
      have l : k ≤ Nat.log 2 (q*U) := Nat.le_of_lt_succ (mem_range.mp h)
      exact b.chunk_bound (Nat.one_le_pow _ _ (by decide))
        ((Nat.pow_le_pow_right (by decide : 0 < 2) l).trans
          (Nat.pow_log_le_self _ (by omega)))
    refine (fourth_grid (range K) W (fun k => chunk F s (2^k)) d).trans ?_
    rw [card_range]
    calc
      _ ≤ A^4 * bandCost M H A := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ka _) (by unfold bandCost; positivity)
      _ = _ := by unfold bandCost; ring
  have mt : fourthMass W t ≤ 16384*A^8*M^2*H := by
    have wt : (W.card:ℝ) ≤ 6*H := by
      have u := b.ht.size (by have := b.up; omega)
      push_cast at u
      unfold H; linarith
    have le : 96*L^4 ≤ 16384*A^8*M^2 := by
      have l := b.loss.trans (show A ≤ A^8 by
        simpa using pow_le_pow_right₀ a (show 1 ≤ 8 by decide))
      have h := le_mul_of_one_le_right (show 0 ≤ A^8 by positivity)
        (one_le_pow₀ (n:=2) b.mp)
      nlinarith [show 0 ≤ L^4 by positivity]
    calc
      _ ≤ ∑ _ ∈ W, (2*L)^4 := by
        refine sum_le_sum fun z hz => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (tail_small (b.primitive z hz) b.sn
          (b.osc z hz) mp b.lp b.up b.long hk) 4
      _ ≤ 6*H*(2*L)^4 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right wt (by positivity)
      _ = 96*L^4*H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right le hp.le
  unfold fourthMass
  rw [sum_congr rfl (fun z hz => congrArg (fun a : ℂ => ‖a‖^4) (sm z hz))]
  exact (fourth_pair W v t mv mt).trans_eq (by unfold H; ring)

end
end GoldbachReview
