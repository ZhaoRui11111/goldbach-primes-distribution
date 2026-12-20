import BandSlider

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.ExponentialSums (vanDerCorput_integral_second_deriv)
variable {η X W F α r D B : ℝ} {j : ℤ} {w a d : ℝ → ℂ}

def bandMoment (a : ℝ → ℂ) (j : ℤ) (α : ℝ) (n : ℕ) (t : ℝ) :=
  bandIntegral a (bandWave j α) n (bandSlide t)

lemma band_moment_diff (ha : ContDiff ℝ ∞ a)
    (db : ∀ {n : ℕ}, n ≤ 4 → ∀ y, ‖iteratedDeriv n a y‖ ≤ D)
    (j : ℤ) (α : ℝ) {n : ℕ} (hn : n ≤ 3) {t : ℝ} (ht : t ∈ compactRange) :
    HasDerivAt (bandMoment a j α n) (bandSpeed t * bandMoment a j α (n+1) t) t := by
  have h := (band_integral_deriv ha n (db (n:=n+1) (by omega)) _ j α).scomp t (band_slide_deriv ht)
  rw [Complex.real_smul] at h
  exact h

lemma band_moment_weight (ha : ContDiff ℝ ∞ a)
    (db : ∀ {n : ℕ}, n ≤ 4 → ∀ y, ‖iteratedDeriv n a y‖ ≤ D)
    (j : ℤ) (α : ℝ) {n : ℕ} (hn : n ≤ 2) :
    Weight (bandMoment a j α n) (fun t => bandSpeed t * bandMoment a j α (n+1) t) := by
  obtain ⟨_,_,w₀,_⟩ := band_speed_facts
  exact ⟨fun _ ht => band_moment_diff ha db j α (by omega) ht,
    w₀.continuous.mul (fun _ ht =>
      (band_moment_diff ha db j α (n:=n+1) (by omega) ht).continuousAt.continuousWithinAt)⟩

lemma band_moment_bound (hw : ContDiff ℝ ∞ w)
    (db : ∀ {n : ℕ}, n ≤ 4 → ∀ y, ‖iteratedDeriv n (logTest w X W) y‖ ≤ D)
    (j : ℤ) (fp : 0 < F) (hp : 0 < η) (hu : η ≤ 1)
    (lo : F*η ≤ 1024*|α|) {n : ℕ} (hn : n ≤ 3) {t : ℝ} (ht : t ∈ compactRange) :
    ‖bandMoment (logTest w X W) j α n t‖ ≤ 4*D*(bandFactor/η)/√F := by
  have u := _root_.abs_le.mp (band_slide_small ht)
  refine band_weighted j fp hp hu lo (band_shift_weight (logTest_smooth hw X W) n _) ?_
    (fun _ _ => db (n:=n+1) (by omega) _)
  constructor
  · exact band_off w X W n (lt_of_lt_of_le (by linarith : 1/2 < -((1/2:ℝ)-2+bandSlide t))
      (neg_le_abs _))
  · exact band_off w X W n (lt_of_lt_of_le (by linarith : 1/2 < 4-2+bandSlide t) (le_abs_self _))

end
end GoldbachReview
