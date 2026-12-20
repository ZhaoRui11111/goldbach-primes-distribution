import GaussWindowSplit
import GaussDerivatives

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

variable {X F B η θ ξ ν δ σ A C x : ℝ} {w : ℝ → ℂ}

def arcHigh (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w) (X η ξ F B : ℝ) :=
  ∑' j : {j : ℤ // j ∉ Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ)},
    arcMode q a hw X η ξ j.val

theorem arcModel_cut (xp : 0 < X) (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (q a : ℕ) [NeZero q] (ξ F B : ℝ) :
    arcModel q a w X ξ = arcPartial q a hw X η ξ F B + arcHigh q a hw X η ξ F B := by
  have h := arcMode_sum xp hw v q a ξ
  exact h.tsum_eq.symm.trans (h.summable.sum_add_tsum_subtype_compl
    (Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ))).symm

def arcTiny (q a : ℕ) [NeZero q] (X η ξ F B : ℝ) :=
  arcFold X η (arcSmallAt q a (primeCutoff_smooth η) X ξ F B)

def arcChosenSum (q a : ℕ) [NeZero q] (X η ξ F B σ : ℝ) :=
  arcFold X η (arcPickedAt q a (primeCutoff_smooth η) X ξ F B σ)

def arcOtherSum (q a : ℕ) [NeZero q] (X η ξ F B σ : ℝ) :=
  arcFold X η (arcLeftAt q a (primeCutoff_smooth η) X ξ F B σ)

theorem SelectedBoxes.gauss_model (b : SelectedBoxes B X δ θ ν σ A C)
    (xp : 1 < X) (hp : 0 < η) (hu : η ≤ 1) (fp : 1 ≤ F)
    (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) (a : ℕ) (ξ : ℝ) :
    arcModel q a (primeCutoff η) X ξ =
      arcTiny q a X η ξ F B + (arcChosenSum q a X η ξ F B σ + arcOtherSum q a X η ξ F B σ)
      + arcHigh q a (primeCutoff_smooth η) X η ξ F B := by
  rw [arcModel_cut (by linarith : 0 < X) (primeCutoff_smooth η)
    (primeCutoff_window hp hu) q a ξ F B,b.arc_split xp fp big]
  rfl

lemma gauss_split_norm {p s m l u v r : ℂ} {D : ℝ} (e : m = l + (u+v) + r)
    (d : ‖s-m‖ ≤ D) :
    ‖p‖ ≤ (‖p-s‖+D+‖r‖+‖l‖) + (‖u‖+‖v‖) := by
  calc
    _ = ‖(((p-s)+(s-m))+r+l) + (u+v)‖ := by rw [e]; congr 1; ring
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_add_le _ _))
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      exact (norm_add_le _ _).trans (add_le_add_right d _)

def arcBudget (q a : ℕ) [NeZero q] (X η x ξ F B : ℝ) :=
  ‖primeWave X x - smoothMangoldt (primeCutoff η) X x‖ +
    8*(1+log X)^2 * X^(-3/4:ℝ) +
    ‖arcHigh q a (primeCutoff_smooth η) X η ξ F B‖ + ‖arcTiny q a X η ξ F B‖

/-- Pointwise reduction to the actual selected and remaining sums.
    The budget lists the four terms that require integral estimates. -/
theorem SelectedBoxes.gauss_point (b : SelectedBoxes B X δ θ ν σ A C)
    (xp : 1 < X) (hp : 0 < η) (hu : η ≤ 1) (fp : 1 ≤ F)
    (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) (ha : a.Coprime q) (x : ℝ) :
    let ξ := X*(x-(a:ℝ)/q)
    ‖primeWave X x‖ ≤ arcBudget q a X η x ξ F B +
      (‖arcChosenSum q a X η ξ F B σ‖ + ‖arcOtherSum q a X η ξ F B σ‖) := by
  have hq : (q:ℝ) ≤ √X := by
    rw [sqrt_eq_rpow]
    exact (le_mul_of_one_le_right (by positivity) fp).trans big
  have t := SelectedBoxes.gauss_model b xp hp hu fp big a (X*(x-(a:ℝ)/q))
  exact gauss_split_norm t (prime_arc_point xp.le hp hu x ha hq).2

end
end GoldbachReview
