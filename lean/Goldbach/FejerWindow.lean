import FejerIntegral

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

/-- A single family of coefficients for each real interval, simultaneously valid on
    every residue class and on the continuous full-length prediction. The common
    majorant for the coefficients is independent of the interval and of N. -/
theorem fejer_window (xp : 0 < X) (rp : 1 ≤ R) (nx : (N:ℝ) ≤ 2*X)
    (ord : I.OrdConnected) (sub : I ⊆ Set.Ioo 0 (N:ℝ)) :
    ∃ c : ℤ → ℂ, (∀ j ∈ FejerFreq R, ‖c j‖ ≤ 2/(1+|(j:ℝ)|)) ∧
      (∀ q a : ℕ, 0 < q →
        (∑ n ∈ Icc 1 N with n ≡ a [MOD q], ‖FejerPoly X R c n - I.indicator
          (fun _ => (1:ℂ)) (n:ℝ)‖) ≤ 100*(X / q / √(R:ℝ) + 1)) ∧
      ‖(∫ y in (0:ℝ)..N, FejerPoly X R c y) - (volume.real I : ℂ)‖ ≤ 100*X/√(R:ℝ) := by
  obtain ⟨a,b,p,h,k,l,u⟩ := fejer_window_range ord sub
  have bu := k.trans nx
  exact ⟨fejerCoeff X R a b, fun j _ => fejerCoeff_bound xp p h bu R j,
    fejer_discrete xp rp nx p bu l u,fejer_integral xp rp nx ord sub p bu l u⟩

end
end GoldbachReview
