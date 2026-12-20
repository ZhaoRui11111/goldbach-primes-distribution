import ActiveBoxes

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


def weightedSum (N : ℕ) (w : ℕ → ℂ) : ArithmeticFunction ℝ →+ ℂ where
  toFun a := ∑ n ∈ Icc 1 N, (a n:ℂ)*w n
  map_zero' := by simp
  map_add' a b := by simp [_root_.add_apply,add_mul,sum_add_distrib]

lemma weightedSum_apply (N : ℕ) (w : ℕ → ℂ) (a : ArithmeticFunction ℝ) :
    weightedSum N w a = ∑ n ∈ Icc 1 N, (a n:ℂ)*w n := rfl

def boxWindow (X η : ℝ) (w : ℕ → ℂ) :=
  ∀ n : ℕ, w n ≠ 0 → η*X ≤ n ∧ (n:ℝ) ≤ 3*X

lemma active_only (hs : s.card ≤ 10) {w : ℕ → ℂ} (hw : boxWindow X η w) (N : ℕ)
    (nz : weightedSum N w (boxArith s k f c) ≠ 0) : Active s k X η := by
  obtain ⟨n,_,hn⟩ := exists_ne_zero_of_sum_ne_zero (show
    ∑ n ∈ Icc 1 N, (boxArith s k f c n:ℂ)*w n ≠ 0 from nz)
  obtain ⟨l,u⟩ := hw n (right_ne_zero_of_mul hn)
  apply box_active (f:=f) (c:=c) hs l u
  intro e
  simp [e] at hn

def muCut (X : ℝ) := ⌊(3*X)^(1/5:ℝ)⌋₊

def boxColumn (X η : ℝ) (w : ℕ → ℂ) (c : Cutoff) (r : ℕ) :=
  ∑ u ∈ activeSet (slots r) (depth X) X η,
    weightedSum ⌊3*X⌋₊ w (boxArith (slots r) (extendIndex u) (ingredients (muCut X) r) c)

lemma active_column {w : ℕ → ℂ} (hw : boxWindow X η w) (c : Cutoff) (hr : r < 5) :
    weightedSum ⌊3*X⌋₊ w (column c (depth X) (muCut X) r) = boxColumn X η w c r := by
  rw [column,map_sum,boxColumn,activeSet]
  exact (sum_filter_of_ne (fun u _ h => active_only (slots_small hr) hw _ h)).symm

/-- The same expansion works with an arbitrary complex test, including
    characters, additive phases and a cutoff on the product variable. -/
theorem mangoldtBoxes (x : 0 < X) {w : ℕ → ℂ} (hw : boxWindow X η w) (c : Cutoff) :
    (∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ)*w n) =
      5*boxColumn X η w c 0 - 10*boxColumn X η w c 1 + 10*boxColumn X η w c 2 -
      5*boxColumn X η w c 3 + boxColumn X η w c 4 := by
  refine Eq.trans (b := weightedSum ⌊3*X⌋₊ w (c.expansion (depth X) (muCut X))) ?_ ?_
  · rw [weightedSum_apply]
    refine sum_congr rfl fun n hn => ?_
    have u := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans
      (Nat.floor_le (by positivity : 0 ≤ 3*X))
    rw [c.dyadicIdentity x u (depth_enough x),muCut]
  · rw [fiveColumns,active_column hw c (by decide : 0 < 5),
      active_column hw c (by decide : 1 < 5),active_column hw c (by decide : 2 < 5),
      active_column hw c (by decide : 3 < 5),active_column hw c (by decide : 4 < 5)]
    norm_num [nsmul_eq_mul]

end
end GoldbachReview
