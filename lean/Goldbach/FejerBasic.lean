import CircleGoals
import CircleParseval

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

def FejerFreq (R : ℕ) : Finset ℤ := Icc (-(R:ℤ)) (R:ℤ)

def FejerPoly (X : ℝ) (R : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ FejerFreq R, c j * e ((j:ℝ)/(4*X)*x)

lemma fejer_frequency {T : ℝ} (xp : 0 < X) (rt : (R:ℝ) ≤ T) (hj : j ∈ FejerFreq R) :
    |(j:ℝ)/(4*X)| ≤ T/(2*X) := by
  have p : |(j:ℝ)| ≤ (R:ℝ) := by
    have h : |j| ≤ (R:ℤ) := _root_.abs_le.mpr (mem_Icc.mp hj)
    exact_mod_cast h
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<4*X),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [abs_nonneg (j:ℝ)]

lemma fejer_poly_cont (X : ℝ) (R : ℕ) (c : ℤ → ℂ) : Continuous (FejerPoly X R c) := by
  unfold FejerPoly e
  fun_prop

end
end GoldbachReview
