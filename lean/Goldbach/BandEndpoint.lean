import BandCost

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter
variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

/-- All conductors, all layers and all five box families are added before the fourth power.
    The common outer sum runs over 1 ≤ q ≤ maxSource X F and all residues modulo q. -/
theorem band_large_fourth :
    ∃ D : ℝ, 0 < D ∧ ∀ {X G F B δ θ ν σ A C T : ℝ},
    GaussReduction X G B δ θ ν σ A C →
      1 ≤ F → F ≤ X^(1/2:ℝ) →
      (∀ q : ℕ, q ≤ maxSource X F → (q.divisors.card:ℝ) ≤ T) →
      ∀ y : ℝ, F ≤ |y| →
      F * bandCombined X (primeWidth X G) F B σ (fun t => y*t) 1 2 ≤
        bandTotalCost X T * (arcLoss X (arcMellinCost (D / primeWidth X G ^ 5)) *
          (log X ^ C * X^(-(ν+θ)/2))) := by
  obtain ⟨D,dp,h⟩ := actual_large_band
  refine ⟨D,dp,?_⟩
  intro X G F B δ θ ν σ A C T b fp fu ht y fy
  have xp := b.scale
  have xl := log_pos xp
  have x := zero_lt_one.trans xp
  have p := b.width.1
  refine band_combined_bound xp (by fun_prop) (zero_le_one.trans fp) ?_ ht (h b fp fu y fy)
  exact mul_nonneg (arcLoss_nonneg xp (by unfold arcMellinCost; positivity)) (by positivity)

theorem band_unit_fourth :
    ∃ D : ℝ, 0 < D ∧ ∀ {X G B δ θ ν σ A C T : ℝ},
    GaussReduction X G B δ θ ν σ A C →
      (∀ q : ℕ, q ≤ maxSource X 1 → (q.divisors.card:ℝ) ≤ T) →
      bandCombined X (primeWidth X G) 1 B σ (fun t => t) (-2) 2 ≤
        bandTotalCost X T * (arcLoss X (4 * arcLowCost (D / primeWidth X G ^ 2) ^ 4) *
          (log X ^ C * X^(-(ν+θ)/2))) := by
  obtain ⟨D,dp,h⟩ := actual_unit_band
  refine ⟨D,dp,?_⟩
  intro X G B δ θ ν σ A C T b ht
  have xp := b.scale
  have xl := log_pos xp
  have x := zero_lt_one.trans xp
  rw [← one_mul (bandCombined ..)]
  refine band_combined_bound xp continuous_id zero_le_one ?_ ht ?_
  · exact mul_nonneg (arcLoss_nonneg xp (by positivity)) (by positivity)
  · intro r hr u hu
    rw [one_mul]
    exact h b r hr u hu

end
end GoldbachReview
