import SourceAverage
import ArcOffset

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

variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}

def branchSeries (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ) (b : SourcePoint → ℂ)
    (q a : ℕ) (x : ℝ) :=
  if _h : NeZero q then sourceSeries hw X W S b q a (arcOffsetX X (q,a) x) else 0

lemma branch_series_eq (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ)
    (b : SourcePoint → ℂ) (a : ℕ) (x : ℝ) :
    branchSeries hw X W S b q a x =
      sourceSeries hw X W S b q a (arcOffsetX X (q,a) x) :=
  dite_eq_left (show NeZero q from inferInstance)

def freqRange (X F B : ℝ) :=
  Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ)

def arcOperator (hw : ContDiff ℝ ∞ w) (X W B : ℝ) (i : ℕ) (b : SourcePoint → ℂ) (x : ℝ) :=
  ∑ p ∈ arcList X, (scaleTile X p i).indicator
    (branchSeries hw X W (freqRange X (2^i) B) b p.1 p.2) x

lemma branch_eq_window (hw : ContDiff ℝ ∞ w) (W B : ℝ) (b : SourcePoint → ℂ)
    (a : ℕ) (x : ℝ) (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) :
    branchSeries hw X W (freqRange X F B) b q a x =
      arcWindow q a (fullWindow X F B) b (arcKernel hw X W) (arcOffsetX X (q,a) x) := by
  rw [branch_series_eq,arcWindow_eq fp big]
  rfl

lemma on_tile (hw : ContDiff ℝ ∞ w) (x1 : 1 ≤ X) (W B : ℝ) (i : ℕ)
    (b : SourcePoint → ℂ) {p : ArcIndex} {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ arcList X) (t : x ∈ scaleTile X p i) :
    arcOperator hw X W B i b x = branchSeries hw X W (freqRange X (2^i) B) b p.1 p.2 x := by
  unfold arcOperator
  rw [sum_eq_single_of_mem p hp,Set.indicator_of_mem t]
  exact fun z hz ne => Set.indicator_of_notMem
    (fun m => ne (tile_unique x1 hx hp t hz m).1) _

lemma arcOperator_measurable (hw : ContDiff ℝ ∞ w) (X W B : ℝ) (i : ℕ)
    (b : SourcePoint → ℂ) : Measurable (arcOperator hw X W B i b) := by
  unfold arcOperator
  refine Finset.measurable_fun_sum _ fun p hp => ?_
  have h := (arcList_iff.mp hp).1.1
  let inst : NeZero p.1 := ⟨Nat.ne_of_gt h⟩
  refine Measurable.indicator ?_ (tile_measurable _ _ _)
  have c : Continuous (sourceSeries hw X W (freqRange X (2^i) B) b p.1 p.2) :=
    continuous_finsetSum _ fun s _ => continuous_const.mul (packet_continuous hw _ _ _ _ s)
  simp only [funext (branch_series_eq (q:=p.1) hw X W (freqRange X (2^i) B) b p.2)]
  exact c.measurable.comp (show Measurable (arcOffsetX X (p.1,p.2)) by unfold arcOffsetX; fun_prop)

end
end GoldbachReview
