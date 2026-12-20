import FejerSynthesis

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

def fejerNear (H a : ℝ) := (Set.Icc (a-H) (a+H)).indicator (fun _ => (1:ℝ))

lemma fejerNear_nonneg (H a x : ℝ) : 0 ≤ fejerNear H a x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma fejerNear_one {H : ℝ} (h : |x-a| ≤ H) : fejerNear H a x = 1 := by
  obtain ⟨m,n⟩ := _root_.abs_le.mp h
  exact Set.indicator_of_mem (s:=Set.Icc (a-H) (a+H)) (a:=x) ⟨by linarith,by linarith⟩ _

theorem fejer_point (xp : 0 < X) (rp : 1 ≤ R)
    (ap : 0 ≤ a) (bu : b ≤ 2*X) (l : Set.Ioo a b ⊆ I) (u : I ⊆ Set.Icc a b)
    (hx : x ∈ Set.Icc (0:ℝ) (2*X)) :
    ‖FejerPoly X R (fejerCoeff X R a b) x - I.indicator (fun _ => (1:ℂ)) x‖ ≤
    fejerNear (4*X/√(R:ℝ)) a x + fejerNear (4*X/√(R:ℝ)) b x + 2/√(R:ℝ) := by
  have e : I.indicator (fun _ => (1:ℂ)) x = ((I.indicator (fun _ => (1:ℝ)) x:ℝ):ℂ) := by
    by_cases m : x ∈ I <;> simp [m]
  rw [fejer_synthesis xp R ap bu hx,e,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have lp : 0 < 4*X := by positivity
  have v : |fejerValue (4*X) R a b x - I.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
    obtain ⟨p,b⟩ := fejerValue_unit lp rp a b x
    by_cases m : x ∈ I
    · rw [Set.indicator_of_mem m]
      exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [Set.indicator_of_notMem m,sub_zero,abs_of_nonneg p]
      exact b
  rcases le_or_gt |x-a| (4*X/√(R:ℝ)) with ha|ha
  · rw [fejerNear_one ha]
    exact v.trans ((le_add_of_nonneg_right (fejerNear_nonneg ..)).trans (le_add_of_nonneg_right
      (by positivity)))
  rcases le_or_gt |x-b| (4*X/√(R:ℝ)) with hb|hb
  · rw [fejerNear_one hb]
    exact v.trans ((le_add_of_nonneg_left (fejerNear_nonneg ..)).trans (le_add_of_nonneg_right
      (by positivity)))
  exact (fejerValue_far lp rp l u ha hb).trans (le_add_of_nonneg_left
    (add_nonneg (fejerNear_nonneg ..) (fejerNear_nonneg ..)))

end
end GoldbachReview
