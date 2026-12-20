import ImprovedCircle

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


/-- Unit scale of the fourth moment with the chosen width and the actual cutoff.
    The same D works simultaneously for all five families and every active box. -/
theorem actual_unit_band :
    ∃ D : ℝ, 0 < D ∧ ∀ {X G B δ θ ν σ A C : ℝ},
    GaussReduction X G B δ θ ν σ A C →
      ∀ r : ℕ, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X (primeWidth X G),
        arcRestTotal (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
          X 1 B σ (arcKernel (primeCutoff_smooth (primeWidth X G)) X
            (volumeScale (slots r) (extendIndex u)))
          (volume.restrict (Set.Icc (-2:ℝ) 2)) ≤
        arcLoss X (4 * arcLowCost (D / primeWidth X G ^ 2) ^ 4) *
          (log X ^ C * X^(-(ν+θ)/2)) := by
  obtain ⟨D,dp,d⟩ := prime_arc_two
  refine ⟨D,dp,?_⟩
  intro X G B δ θ ν σ A C h r hr u m
  have b := h.boxes (F:=1) le_rfl (one_le_rpow h.scale.le (by norm_num))
    (primeWidth X G) hr u m
  have w := (mem_filter.mp m).2.2
  obtain ⟨p⟩ := d X _ _ (zero_lt_one.trans h.scale)
    (zero_lt_one.trans_le (volume_one _ _)) w h.width.1 h.width.2
  exact b.arc_unit h.scale (primeCutoff_smooth _) p w


end
end GoldbachReview
