import BoxIndex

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


def volumeScale (s : Finset ℕ) (k : ℕ → ℕ) := ∏ i ∈ s, lengths k i
def Active (s : Finset ℕ) (k : ℕ → ℕ) (X η : ℝ) :=
  η*X ≤ 1024*volumeScale s k ∧ volumeScale s k ≤ 3072*X

lemma volume_one (s : Finset ℕ) (k : ℕ → ℕ) : 1 ≤ volumeScale s k :=
  one_le_prod₀ (fun _ _ => one_le_pow₀ (by norm_num))

lemma box_support (nz : boxArith s k f c n ≠ 0) :
    volumeScale s k ≤ 2^s.card * (n:ℝ) ∧ (n:ℝ) ≤ 2^s.card * volumeScale s k := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp [boxArith,ArithmeticFunction.one_apply] at nz
    simp [volumeScale,nz]
  | @insert i s hi ih =>
    rw [boxArith,prod_insert hi,ArithmeticFunction.mul_apply] at nz
    obtain ⟨⟨a,b⟩,hm,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
    have hab : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hm).1
    have ha : c.weight (k i) a ≠ 0 :=
      left_ne_zero_of_mul (show c.weight (k i) a * f i a ≠ 0 from left_ne_zero_of_mul ne)
    obtain ⟨l,u⟩ := c.support ha
    obtain ⟨v,w⟩ := ih (right_ne_zero_of_mul ne)
    have p : 0 ≤ volumeScale s k := zero_le_one.trans (volume_one _ _)
    have av : lengths k i ≤ 2*(a:ℝ) := by unfold lengths; linarith
    rw [show volumeScale (insert i s) k = lengths k i * volumeScale s k from prod_insert hi,
      card_insert_of_notMem hi,← hab,Nat.cast_mul,pow_succ]
    constructor
    · exact (mul_le_mul av v p (by positivity)).trans_eq (by ring)
    · exact (mul_le_mul u w (by positivity) (by positivity)).trans_eq (by unfold lengths; ring)

lemma box_active (hs : s.card ≤ 10) (lo : η*X ≤ n) (up : (n:ℝ) ≤ 3*X)
    (nz : boxArith s k f c n ≠ 0) : Active s k X η := by
  obtain ⟨l,u⟩ := box_support nz
  have p : (2:ℝ)^s.card ≤ 1024 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs).trans (by norm_num)
  exact ⟨lo.trans (u.trans (mul_le_mul_of_nonneg_right p
    (zero_le_one.trans (volume_one _ _)))),
    l.trans ((mul_le_mul_of_nonneg_right p (Nat.cast_nonneg n)).trans (by linarith))⟩

def activeSet (s : Finset ℕ) (L : ℕ) (X η : ℝ) :=
  (indexSet s L).filter fun u => Active s (extendIndex u) X η

lemma active_count (hs : s.card ≤ 10) (L : ℕ) (X η : ℝ) :
    (activeSet s L X η).card ≤ (L+1)^10 := by
  refine (card_filter_le ..).trans ?_
  rw [indexSet_card]
  exact Nat.pow_le_pow_right (by omega) hs

def depth (X : ℝ) := Nat.log 2 ⌊3*X⌋₊ + 1

lemma depth_enough (x : 0 < X) : 3*X ≤ (2:ℝ)^depth X := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊3*X⌋₊
  rw [Nat.floor_lt (by positivity)] at h
  exact h.le.trans_eq (by push_cast; rfl)

lemma depth_bound (x : 1 < X) : (depth X : ℝ)+1 ≤ 8*(1+log X) := by
  have xp : 0 < X := by linarith
  have n : ⌊3*X⌋₊ ≠ 0 := Nat.ne_of_gt ((Nat.one_le_floor_iff _).mpr (by linarith))
  have h : (2:ℝ)^Nat.log 2 ⌊3*X⌋₊ ≤ 3*X := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast Nat.pow_log_le_self 2 n
  have t := log_le_log (by positivity) h
  rw [log_pow,log_mul (by norm_num) xp.ne'] at t
  unfold depth
  push_cast
  have g : 0 ≤ (Nat.log 2 ⌊3*X⌋₊:ℝ) := by positivity
  nlinarith [log_two_gt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),log_pos x]

theorem active_count_log (hs : s.card ≤ 10) (x : 1 < X) (η : ℝ) :
    ((activeSet s (depth X) X η).card:ℝ) ≤ (8*(1+log X))^10 := by
  refine (Nat.cast_le.mpr (active_count hs (depth X) X η)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (depth_bound x) _

end
end GoldbachReview
