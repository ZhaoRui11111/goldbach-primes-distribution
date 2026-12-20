import HeightWindow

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
  {c : Cutoff} {X η F B A h δ : ℝ} {n L U r : ℕ}

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {v : ℕ → ℝ}


omit [NeZero q] in
lemma PrimeLayer.factor_cap (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    (z : Sample q) {i : ℕ} (hi : i ∈ s) :
    ‖(packets c f k i).eval z‖ ≤ X^13 := by
  have ax : A ≤ X := by linarith [a.budget,a.big]
  have u : 2 ≤ X := by linarith [a.big]
  have t := r.packet_trivial a.logsOnly ax r.prod hi z
  have size := box_lengths a.logsOnly ax r.prod hi
  have ap : 0 < A := by linarith [a.big]
  refine t.trans ?_
  calc
    _ ≤ X*X^10*X^2 := by unfold lengths at *; gcongr
    _ = _ := by ring

lemma scaled_factor_range (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    {z : Sample q} (hz : z ∈ significant q J s k f c X) {i : ℕ} (hi : i ∈ s) :
    1 ≤ X^131*‖(packets c f k i).eval z‖ ∧
    X^131*‖(packets c f k i).eval z‖ ≤ X^144 := by
  have x := a.scale
  have xp : 0 < X := by linarith
  constructor
  · have upper : (∏ j ∈ s.erase i, ‖(packets c f k j).eval z‖) ≤ (X^13)^10 := by
      have m : (s.erase i).card ≤ 10 := (card_le_card (erase_subset _ _)).trans r.small
      have t : (∏ j ∈ s.erase i, ‖(packets c f k j).eval z‖) ≤ ∏ _j ∈ s.erase i, X^13 :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ hj =>
          r.factor_cap a z (mem_of_mem_erase hj))
      rw [prod_const] at t
      exact t.trans (pow_le_pow_right₀ (one_le_pow₀ x.le) m)
    have p := significant_product xp hz
    rw [← prod_erase_mul _ _ hi] at p
    refine p.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right upper (norm_nonneg _)) xp.le).trans_eq ?_)
    ring
  · exact (mul_le_mul_of_nonneg_left (r.factor_cap a z hi) (by positivity)).trans_eq (by ring)

def lastLevel (X : ℝ) := Nat.log 2 ⌊X^144⌋₊
def levelOf (X d : ℝ) := Nat.log 2 ⌊X^131*d⌋₊
def levelBase (X : ℝ) (j : ℕ) := 2^j / X^131

set_option maxRecDepth 4000 in
lemma levelOf_range (xp : 0 < X) {d : ℝ} (u : 1 ≤ X^131*d) (v : X^131*d ≤ X^144) :
    levelOf X d ≤ lastLevel X ∧
    levelBase X (levelOf X d) ≤ d ∧ d < 2*levelBase X (levelOf X d) := by
  have n : ⌊X^131*d⌋₊ ≠ 0 := Nat.ne_of_gt ((Nat.one_le_floor_iff _).mpr u)
  have l : (2:ℝ)^levelOf X d ≤ X^131*d := by
    refine le_trans ?_ (Nat.floor_le (by linarith : 0 ≤ X^131*d))
    exact_mod_cast Nat.pow_log_le_self 2 n
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊X^131*d⌋₊
  rw [Nat.floor_lt (by linarith : 0 ≤ X^131*d)] at h
  push_cast at h
  rw [pow_succ' (2:ℝ) (Nat.log 2 ⌊X^131*d⌋₊)] at h
  refine ⟨Nat.log_mono_right (Nat.floor_mono v),?_,?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact l)
  · rw [levelBase,← mul_div_assoc,lt_div_iff₀ (by positivity),mul_comm d]
    unfold levelOf
    exact h

lemma lastLevel_bound (x : 1 < X) :
    (lastLevel X:ℝ)+1 ≤ 300*(1+log X) := by
  have p : 0 < X := by linarith
  have n : ⌊X^144⌋₊ ≠ 0 := Nat.ne_of_gt ((Nat.one_le_floor_iff _).mpr (one_le_pow₀ x.le))
  have h : (2:ℝ)^lastLevel X ≤ X^144 := by
    refine le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ X^144))
    exact_mod_cast Nat.pow_log_le_self 2 n
  have t := log_le_log (by positivity) h
  rw [log_pow,log_pow] at t
  push_cast at t
  have g : 0 ≤ (lastLevel X:ℝ) := by positivity
  nlinarith [log_two_gt_d9,log_pos x]

end
end GoldbachReview
