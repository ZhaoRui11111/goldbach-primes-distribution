import BandProfile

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

/-- Both signs at each active scale use the same constant and actual smoothing width. -/
theorem actual_large_band :
    ∃ D : ℝ, 0 < D ∧ ∀ {X G F B δ θ ν σ A C : ℝ},
    GaussReduction X G B δ θ ν σ A C →
      1 ≤ F → F ≤ X^(1/2:ℝ) → ∀ y : ℝ, F ≤ |y| →
      ∀ r : ℕ, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X (primeWidth X G),
        F * arcRestTotal (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
          X F B σ (fun j t => arcKernel (primeCutoff_smooth (primeWidth X G)) X
            (volumeScale (slots r) (extendIndex u)) j (y*t))
          (volume.restrict (Set.Icc (1:ℝ) 2)) ≤
        arcLoss X (arcMellinCost (D / primeWidth X G ^ 5)) *
          (log X ^ C * X^(-(ν+θ)/2)) := by
  obtain ⟨D,dp,p⟩ := prime_band_profile
  refine ⟨D,dp,?_⟩
  intro X G F B δ θ ν σ A C h fp fu y fy r hr u m
  have b := h.boxes fp fu (primeWidth X G) hr u m
  have w := (mem_filter.mp m).2
  exact b.arc_signed h.scale fp (primeCutoff_smooth _) y bandWindow_one
    (fun j => (p (j:=j) (zero_lt_one.trans h.scale)
      (zero_lt_one.trans_le (volume_one _ _)) w.1 w.2 h.width.1 h.width.2
      (zero_lt_one.trans_le fp) fy).some)

end
end GoldbachReview
