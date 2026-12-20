import GaussWindow
import GaussPrimeError
import KernelSeries

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

namespace GoldbachReview

open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open MeasureTheory

variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X F B η ξ : ℝ} {w : ℝ → ℂ}

abbrev BoxFunc := (r : ℕ) → Indices (slots r) → ℂ

def arcFold (X η : ℝ) (g : BoxFunc) :=
  let D := fun r => ∑ u ∈ activeSet (slots r) (depth X) X η, g r u
  5*D 0 - 10*D 1 + 10*D 2 - 5*D 3 + D 4

lemma arcFold_add (X η : ℝ) (g h : BoxFunc) :
    arcFold X η (fun r u => g r u + h r u) = arcFold X η g + arcFold X η h := by
  simp only [arcFold,sum_add_distrib]
  ring

lemma arcFold_congr {g h : BoxFunc} (m : ∀ r, r < 5 →
    ∀ u ∈ activeSet (slots r) (depth X) X η, g r u = h r u) :
    arcFold X η g = arcFold X η h := by
  have e (r : ℕ) (hr : r < 5) :
      (∑ u ∈ activeSet (slots r) (depth X) X η, g r u) =
        ∑ u ∈ activeSet (slots r) (depth X) X η, h r u :=
    sum_congr rfl (m r hr)
  simp only [arcFold,e 0 (by decide),e 1 (by decide),e 2 (by decide),
    e 3 (by decide),e 4 (by decide)]

def arcBoxAt (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w)
    (X ξ : ℝ) (W : Finset SourcePoint) (r : ℕ) (u : Indices (slots r)) :=
  arcWindow q a W
    (sourceCoeff (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff X)
    (arcKernel hw X (volumeScale (slots r) (extendIndex u))) ξ

theorem arcWindow_column (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    (hw : ContDiff ℝ ∞ w) (a : ℕ) (η ξ B : ℝ) (r : ℕ) :
    (∑ j ∈ Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ),
      ∑ s ∈ arcSources q, arcFactor q a s *
        kernelColumn s.2 (oscillatingTest_smooth hw ξ) X η standardCutoff r j) =
    ∑ u ∈ activeSet (slots r) (depth X) X η,
      arcBoxAt q a hw X ξ (fullWindow X F B) r u := by
  simp only [arcBoxAt,arcWindow_eq fp big,kernelColumn,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  rfl

def arcPartial (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w) (X η ξ F B : ℝ) :=
  ∑ j ∈ Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ), arcMode q a hw X η ξ j

/-- Finite form of (7) on the actual frequency window. -/
theorem arcPartial_eq (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    (hw : ContDiff ℝ ∞ w) (a : ℕ) (η ξ B : ℝ) :
    arcPartial q a hw X η ξ F B =
      arcFold X η (arcBoxAt q a hw X ξ (fullWindow X F B)) := by
  have l := arcWindow_column fp big hw a η ξ B
  simp only [arcFold,← l]
  simp only [arcPartial,arcMode,combinedMode,mul_add,mul_sub,
    sum_add_distrib,sum_sub_distrib]
  simp only [mul_left_comm (arcFactor q a _) (5:ℂ),mul_left_comm (arcFactor q a _) (10:ℂ),
    ← mul_sum]

end
end GoldbachReview
