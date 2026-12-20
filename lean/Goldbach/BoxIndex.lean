import ProcessedLayers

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


/-- A dyadic index for each slot in a finite convolution. -/
abbrev Indices (s : Finset ℕ) := ∀ i : ℕ, i ∈ s → ℕ
def indexSet (s : Finset ℕ) (L : ℕ) : Finset (Indices s) :=
  s.pi (fun _ => range (L+1))
def extendIndex {s : Finset ℕ} (u : Indices s) (i : ℕ) : ℕ :=
  if hi : i ∈ s then u i hi else 0

lemma indexSet_card (s : Finset ℕ) (L : ℕ) : (indexSet s L).card = (L+1)^s.card := by
  simp [indexSet,card_pi]

def slots (r : ℕ) := range (2*r+2)
def ingredients (U r i : ℕ) : ArithmeticFunction ℝ :=
  if i = 0 then ArithmeticFunction.log else
    if i ≤ r+1 then cutMu U else (ζ : ArithmeticFunction ℝ)

lemma ingredients_kind (U r i : ℕ) : InputKind U (ingredients U r i) := by
  unfold ingredients InputKind
  split_ifs <;> simp

lemma slots_small {r : ℕ} (hr : r < 5) : (slots r).card ≤ 10 := by
  rw [slots,card_range]
  omega

def boxArith (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :=
  ∏ i ∈ s, c.piece (f i) (k i)

lemma boxDistribute (s : Finset ℕ) (L : ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :
    (∏ i ∈ s, c.total L (f i)) =
    ∑ u ∈ indexSet s L, boxArith s (extendIndex u) f c := by
  unfold Cutoff.total indexSet
  rw [prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [boxArith,← prod_attach s]
  refine prod_congr rfl fun i _ => ?_
  rw [extendIndex,dite_eq_left i.property]

def column (c : Cutoff) (L U r : ℕ) :=
  ∑ u ∈ indexSet (slots r) L, boxArith (slots r) (extendIndex u) (ingredients U r) c

theorem column_eq (c : Cutoff) (L U : ℕ) {r : ℕ} (hr : r < 5) :
    column c L U r = (c.total L (cutMu U))^(r+1) *
      (c.total L (ζ : ArithmeticFunction ℝ))^r * c.total L ArithmeticFunction.log := by
  rw [column,← boxDistribute]
  interval_cases r <;>
    norm_num [slots,prod_range_succ,ingredients] <;> ring

/-- The five coefficients are outside the convolution sums. -/
theorem boxes_eq (c : Cutoff) (L U : ℕ) :
    c.expansion L U = 5*column c L U 0 - 10*column c L U 1 +
      10*column c L U 2 - 5*column c L U 3 + column c L U 4 := by
  rw [column_eq c L U (by decide : 0 < 5), column_eq c L U (by decide : 1 < 5),
    column_eq c L U (by decide : 2 < 5),column_eq c L U (by decide : 3 < 5),
    column_eq c L U (by decide : 4 < 5)]
  unfold Cutoff.expansion
  ring

theorem fiveColumns {G : Type*} [AddCommGroup G] (T : ArithmeticFunction ℝ →+ G)
    (c : Cutoff) (L U : ℕ) :
    T (c.expansion L U) = 5 • T (column c L U 0) - 10 • T (column c L U 1) +
      10 • T (column c L U 2) - 5 • T (column c L U 3) + T (column c L U 4) := by
  rw [boxes_eq]
  simp only [map_add,map_sub,← map_nsmul]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]

end
end GoldbachReview
