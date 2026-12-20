import GaussTruncation
import ArcFourthGauss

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

variable {X F B η θ ξ ν δ σ A : ℝ} {w : ℝ → ℂ}
  {S : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}

lemma arcFactor_val (q a : ℕ) [NeZero q] (s : Source) :
    arcFactor q (a:ZMod q).val s = arcFactor q a s := by
  rw [arcFactor,arcFactor,ZMod.natCast_zmod_val]

def arcRest (q a : ℕ) [NeZero q] (S : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g) (X F B σ : ℝ)
    (K : ℤ → ℝ → ℂ) (ξ : ℝ) :=
  ∑ i ∈ range (maxSource X F) with i+1 ∣ q,
    ∑ u ∈ leftKeys S k X (((i+1:ℕ):ℝ)*F) σ,
      arcResponse q (sampleLayer (i+1) (windowHeight X F B) S k f hc X u)
        (boxCoeff S k f c X) K (a:ZMod q) ξ

def arcDiscard (S : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) (X F B : ℝ) :=
  (fullWindow X F B).filter fun z => ‖sourceCoeff S k f c X z‖ < 1/X^2

set_option maxRecDepth 4000 in
theorem AllSources.arc_split (r : AllSources S k f hc X F B δ θ ν σ A)
    (x : 1 < X) (fp : 1 ≤ F) (q a : ℕ) [NeZero q] (K : ℤ → ℝ → ℂ) (ξ : ℝ) :
    arcWindow q a (fullWindow X F B) (sourceCoeff S k f c X) K ξ =
      arcWindow q a (arcDiscard S k f c X F B) (sourceCoeff S k f c X) K ξ +
      (arcWindow q a (picked S k f hc X F B σ) (sourceCoeff S k f c X) K ξ +
        arcRest q a S k f hc X F B σ K ξ) := by
  let g := fun z : SourcePoint =>
    if z.1.1 ∣ q then arcFactor q a z.1 * sourceCoeff S k f c X z * K z.2 ξ else 0
  have h (W : Finset SourcePoint) :
      arcWindow q a W (sourceCoeff S k f c X) K ξ = ∑ z ∈ W, g z := by
    rw [arcWindow,sum_filter]
  rw [h,h,h,r.split x fp g]
  congr 2
  rw [arcRest,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun u _ => ?_
  rw [arcResponse,ite_sum_zero]
  refine sum_congr rfl fun z _ => ?_
  rw [arcFactor_val]
  rfl

def arcSmallAt (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w)
    (X ξ F B : ℝ) (r : ℕ) (u : Indices (slots r)) :=
  arcBoxAt q a hw X ξ (arcDiscard (slots r) (extendIndex u)
    (ingredients (muCut X) r) standardCutoff X F B) r u

def arcPickedAt (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w)
    (X ξ F B σ : ℝ) (r : ℕ) (u : Indices (slots r)) :=
  arcBoxAt q a hw X ξ (picked (slots r) (extendIndex u)
    (ingredients (muCut X) r) standardCutoff_smooth X F B σ) r u

def arcLeftAt (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w)
    (X ξ F B σ : ℝ) (r : ℕ) (u : Indices (slots r)) :=
  arcRest q a (slots r) (extendIndex u) (ingredients (muCut X) r)
    standardCutoff_smooth X F B σ (arcKernel hw X (volumeScale (slots r) (extendIndex u))) ξ

theorem SelectedBoxes.arc_split {C : ℝ} (b : SelectedBoxes B X δ θ ν σ A C)
    (x : 1 < X) (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    (hw : ContDiff ℝ ∞ w) (a : ℕ) (η ξ : ℝ) :
    arcPartial q a hw X η ξ F B =
      arcFold X η (arcSmallAt q a hw X ξ F B) +
        (arcFold X η (arcPickedAt q a hw X ξ F B σ) +
          arcFold X η (arcLeftAt q a hw X ξ F B σ)) := by
  have t : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n:=q)
  have fm := (le_mul_of_one_le_left (zero_le_one.trans fp) t).trans big
  rw [arcPartial_eq fp big,← arcFold_add,← arcFold_add]
  apply arcFold_congr
  intro r hr u hu
  exact AllSources.arc_split (b fp fm η hr u hu).sources x fp q a
    (arcKernel hw X (volumeScale (slots r) (extendIndex u))) ξ

end
end GoldbachReview
