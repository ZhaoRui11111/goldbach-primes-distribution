import GridShiftAssemble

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



variable {X θ T t s G B σ D x : ℝ}

variable {C : ℝ}

/-- A loss exponent independent of T suffices. All sufficiently large
    modulation exponents work, in both orders of the minor-arc form. -/
theorem grid_shift_outcome (th : θ < 1/2)
    (h : ∀ᶠ X : ℝ in atTop, ∀ T t s : ℝ, 0 < T → |t| ≤ T/(2*X) → s = 1 ∨ s = -1 →
      ∀ i : ℕ, (2:ℝ)^i ≤ X^(1/2:ℝ) → ∀ r, r < 5 →
      ∀ u ∈ activeSet (slots r) (depth X) X (primeWidth X G),
        shiftForm X θ T t s (fun x => ‖gridPickedOp X G B σ i x r u‖^2) ≤
          log X^C * gridCost X T (X^θ)^(1/31:ℝ)) :
    ∃ P₀ : ℝ, 4*G < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ᶠ X : ℝ in atTop,
      IntegrableOn (fun x => circleChosen X G B σ x ^ 2) shiftDomain ∧
      (let T := log X^P
       ∀ t s : ℝ, |t| ≤ T/(2*X) → s = 1 ∨ s = -1 →
         shiftForm X θ T t s (fun x => circleChosen X G B σ x ^ 2) ≤ log X^(-G-10)) := by
  obtain ⟨A,_,a⟩ := gridFoldLoss_log
  refine ⟨max (4*G+1) (62*(A+C+G+11)),lt_of_lt_of_le (by linarith) (le_max_left _ _),?_⟩
  intro P hp
  have b := gridCost_power (C:=A+C) (G:=G) th ((le_max_right _ _).trans hp)
  filter_upwards [h,a,b,eventually_gt_atTop 1] with X m f l xp
  let T := log X^P
  have x0 := zero_lt_one.trans xp
  have lg := log_pos xp
  have p : 0 < T := by unfold T; positivity
  have nn : 0 ≤ gridCost X T (X^θ)^(1/31:ℝ) :=
    rpow_nonneg (gridCost_nonnegative x0 _ _) _
  have dp : 0 ≤ log X^C * gridCost X T (X^θ)^(1/31:ℝ) := by positivity
  have r (t s : ℝ) (u : |t| ≤ T/(2*X)) (e : s = 1 ∨ s = -1) :=
    grid_shift_assemble xp th.le e dp (m T t s p u e)
  refine ⟨(r 0 1 (by rw [abs_zero]; positivity) (.inl rfl)).1,?_⟩
  dsimp only
  intro t s u e
  refine (r t s u e).2.trans ?_
  rw [rpow_add lg,mul_assoc] at l
  exact (mul_le_mul_of_nonneg_right f.2 dp).trans l

end
end GoldbachReview
