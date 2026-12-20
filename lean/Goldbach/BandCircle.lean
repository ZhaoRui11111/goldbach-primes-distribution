import BandArea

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

variable {y G t x : ℝ} {i : ℕ}

/-- Fourth moment on the original fundamental domain with the explicit losses
    from the divisor count, smooth cutoff, layer and box counts, and dyadic scales. -/
theorem band23 :
    ∃ D₁ D₂ : ℝ, 0 < D₁ ∧ 0 < D₂ ∧ ∀ {X G B δ θ ν σ A C T : ℝ},
    GaussReduction X G B δ θ ν σ A C →
    (∀ q : ℕ, (q:ℝ) ≤ X^(1/2:ℝ) → (q.divisors.card:ℝ) ≤ T) →
    IntegrableOn (fun x => circleOther X G B σ x ^ 4) (Set.Ioc 0 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, circleOther X G B σ x ^ 4) ≤
      bandBudget X G D₁ D₂ T * (log X ^ C * X^(-(ν+θ)/2)) := by
  obtain ⟨D₁,p₁,l⟩ := band_unit_fourth
  obtain ⟨D₂,p₂,u⟩ := band_large_fourth
  refine ⟨D₁,D₂,p₁,p₂,?_⟩
  intro X G B δ θ ν σ A C T b ht
  have x := b.scale
  have xp := zero_lt_one.trans x
  have y := log_pos x
  have t (F : ℝ) (fp : 1 ≤ F) (q : ℕ) (hq : q ≤ maxSource X F) : (q.divisors.card:ℝ) ≤ T := by
    refine ht q ?_
    by_cases e : q = 0
    · rw [e,Nat.cast_zero]
      positivity
    let inst : NeZero q := ⟨e⟩
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) fp).trans (from_window x fp hq)
  have tp : 0 ≤ T := (Nat.cast_nonneg _).trans (ht 0 (by simp; positivity))
  have cp : 0 ≤ bandTotalCost X T := mul_nonneg (by positivity) (bandLayerCost_nonneg tp X)
  have hp : 0 ≤ log X ^ C * X^(-(ν+θ)/2) := by positivity
  have w := b.width.1
  have d : 0 ≤ arcLoss X (arcMellinCost (D₂ / primeWidth X G ^ 5)) :=
    arcLoss_nonneg x (by unfold arcMellinCost; positivity)
  have v : 0 ≤ arcLoss X (4*arcLowCost (D₁ / primeWidth X G ^ 2) ^ 4) :=
    arcLoss_nonneg x (by positivity)
  obtain ⟨i,z⟩ := band_circle_area x G (mul_nonneg cp (mul_nonneg d hp))
    (mul_nonneg cp (mul_nonneg v hp)) (l b (t 1 le_rfl))
    (fun {F} fp fu => u b fp fu (t F fp))
  exact ⟨i,z.trans_eq (by unfold bandBudget; ring)⟩

end
end GoldbachReview
