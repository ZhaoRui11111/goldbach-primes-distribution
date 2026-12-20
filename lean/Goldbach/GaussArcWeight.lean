import GaussAmplitude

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

variable {X W η : ℝ}

theorem cutoff_shape_two :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 0 < r → r ≤ 3072 → ∀ η : ℝ, 0 < η → η ≤ 1 →
      Nonempty (ArcTwo (fun x => primeCutoff η (arcShape r x)) (D/η^2)) := by
  obtain ⟨C,p,h⟩ := primeCutoff_three
  have pos : 0 < shapeCap := by unfold shapeCap; positivity
  refine ⟨(1+shapeCap+shapeCap^2)*C,by positivity,?_⟩
  intro r rp ru η hp hu
  have a := step_comp_weight (primeCutoff_smooth η) r
  have b := step_comp_weight (contDeriv (primeCutoff_smooth η)).2.1 r
  have m := (stepSlope_weight r).arcMul b
  refine ⟨⟨_,a,_,m,?_⟩⟩
  intro x hx
  obtain ⟨v,t⟩ := stepSlope_bounds rp ru hx
  obtain ⟨h₀,h₁,h₂⟩ := h η hp hu (arcShape r x)
  have c : 0 < C/η^2 := by positivity
  rw [mul_div_assoc]
  refine ⟨h₀.trans ?_,(arc_mul_bound v h₁).trans ?_,?_⟩
  · exact le_mul_of_one_le_left c.le (by nlinarith [sq_nonneg shapeCap])
  · exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg shapeCap]) c.le
  · refine (norm_add_le ..).trans ((add_le_add (arc_mul_bound t h₁)
      (arc_mul_bound v (arc_mul_bound v h₂))).trans ?_)
    rw [← mul_assoc,← add_mul,← sq]
    exact mul_le_mul_of_nonneg_right (by linarith) c.le

theorem prime_arc_two :
    ∃ D : ℝ, 0 < D ∧ ∀ X W η : ℝ, 0 < X → 0 < W → W ≤ 3072*X → 0 < η → η ≤ 1 →
      Nonempty (ArcTwo (arcShift (primeCutoff η) X W) (D/η^2)) := by
  let a := fun x : ℝ => (logWindow (x-2):ℂ)
  have ac : ContDiff ℝ ∞ a := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact complex_lift ((logWindow_smooth.comp
      (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x-2))).contDiffAt)
  obtain ⟨C,p,⟨t⟩⟩ := smooth_arc_two ac
  obtain ⟨D,d,m⟩ := cutoff_shape_two
  refine ⟨4*C*D,by positivity,fun X W η xp wp wu hp hu => ?_⟩
  obtain ⟨u⟩ := m (W/X) (by positivity) ((div_le_iff₀ xp).mpr wu) η hp hu
  have e : arcShift (primeCutoff η) X W =
      fun x => a x * primeCutoff η (arcShape (W/X) x) := by
    ext x
    simp only [arcShift,logTest,a,arcShape,div_mul_eq_mul_div]
  rw [e,mul_div_assoc]
  exact ⟨t.mul u⟩

end
end GoldbachReview
