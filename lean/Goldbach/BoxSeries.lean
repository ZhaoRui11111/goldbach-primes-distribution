import LogKernel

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

variable {q N : ℕ}


def twistTest (χ : DirichletCharacter ℂ q) (w : ℝ → ℂ) (X : ℝ) (n : ℕ) :=
  χ n * w (n/X)

def RealWindow (η : ℝ) (w : ℝ → ℂ) : Prop :=
  ∀ t, w t ≠ 0 → η ≤ t ∧ t ≤ 3

lemma RealWindow.twist {w : ℝ → ℂ} (v : RealWindow η w) (x : 0 < X)
    (χ : DirichletCharacter ℂ q) : boxWindow X η (twistTest χ w X) := by
  intro n h
  obtain ⟨l,u⟩ := v _ (right_ne_zero_of_mul h)
  exact ⟨(le_div_iff₀ x).mp l,(div_le_iff₀ x).mp u⟩

lemma weighted_extend {w : ℕ → ℂ} (hw : boxWindow X η w) (a : ArithmeticFunction ℝ)
    (h : ⌊3*X⌋₊ ≤ N) :
    weightedSum N w a = weightedSum ⌊3*X⌋₊ w a := by
  rw [weightedSum_apply,weightedSum_apply]
  symm
  refine sum_subset (Icc_subset_Icc_right h) ?_
  intro n hn ne
  have e : w n = 0 := by
    by_contra b
    exact ne (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_floor (hw n b).2⟩)
  rw [e,mul_zero]

def modeCoeff (χ : DirichletCharacter ℂ q) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (X : ℝ) (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (j : ℤ) :=
  boxCoeff s k f c X (Additive.ofMul χ,j) * boxKernel hw X (volumeScale s k) j

/-- The one-character series from (7), including the factor 1/X
    and the exact phase -j log(W)/32. -/
theorem boxSeries {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (x : 0 < X) (χ : DirichletCharacter ℂ q) (hs : s.card ≤ 10)
    (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :
    HasSum (modeCoeff χ hw X s k f c)
      (weightedSum ⌊3*X⌋₊ (twistTest χ w X) (boxArith s k f c) / (X:ℂ)) := by
  let N := max ⌊3*X⌋₊ ⌈boxCap s k⌉₊
  have big : boxCap s k ≤ N :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [← weighted_extend (v.twist x χ) _ (le_max_left _ _ : ⌊3*X⌋₊ ≤ N),weightedSum_apply]
  have m := hasSum_sum (s:=Icc 1 N)
    (f:=fun n j => (boxArith s k f c n:ℂ) * phase q n (Additive.ofMul χ,j) *
      e (-(j:ℝ)*log (volumeScale s k)/32) * boxKernel hw X (volumeScale s k) j)
    (a:=fun n => (boxArith s k f c n:ℂ) * twistTest χ w X n)
    (fun n hn => box_series_term hw X hs χ (mem_Icc.mp hn).1 k f c)
  refine (m.div_const (X:ℂ)).congr_fun fun j => ?_
  rw [modeCoeff,boxCoeff,← box_transform (N:=N) _ big,
    sampleTransform,weightedSum_apply,← sum_mul,← sum_mul]
  unfold volumeScale
  ring

def kernelColumn (χ : DirichletCharacter ℂ q) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (X η : ℝ) (c : Cutoff) (r : ℕ) (j : ℤ) :=
  ∑ u ∈ activeSet (slots r) (depth X) X η,
    modeCoeff χ hw X (slots r) (extendIndex u) (ingredients (muCut X) r) c j

theorem columnSeries {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (x : 0 < X) (χ : DirichletCharacter ℂ q) (c : Cutoff) (hr : r < 5) :
    HasSum (kernelColumn χ hw X η c r) (boxColumn X η (twistTest χ w X) c r / (X:ℂ)) := by
  rw [boxColumn,sum_div]
  apply hasSum_sum
  exact fun _ _ => boxSeries hw v x χ (slots_small hr) _ _ c

def combinedMode (χ : DirichletCharacter ℂ q) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (X η : ℝ) (c : Cutoff) (j : ℤ) :=
  let D := kernelColumn χ hw X η c
  5*D 0 j - 10*D 1 j + 10*D 2 j - 5*D 3 j + D 4 j

theorem mangoldtSeries {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (x : 0 < X) (χ : DirichletCharacter ℂ q) (c : Cutoff) :
    HasSum (combinedMode χ hw X η c)
      ((∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ)*twistTest χ w X n) / (X:ℂ)) := by
  have a := columnSeries hw v x χ c (by decide : 0 < 5)
  have b := columnSeries hw v x χ c (by decide : 1 < 5)
  have d := columnSeries hw v x χ c (by decide : 2 < 5)
  have g := columnSeries hw v x χ c (by decide : 3 < 5)
  have h := columnSeries hw v x χ c (by decide : 4 < 5)
  rw [mangoldtBoxes x (v.twist x χ) c]
  simp only [add_div,sub_div,mul_div_assoc]
  exact ((((a.mul_left 5).sub (b.mul_left 10)).add (d.mul_left 10)).sub (g.mul_left 5)).add h

end
end GoldbachReview
