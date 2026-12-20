import HighTotal
import GaussTiny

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


variable {X G B δ θ ν σ A C : ℝ}

/-- Combine the two frequency errors with the smoothing and nonunit cost.
    Everything is integrated on the same fundamental domain. -/
theorem circle_error (r : GaussReduction X G B δ θ ν σ A C)
    (H S : ℝ → ℝ) (ih : IntegrableOn H (Set.Ioc 0 1)) (is' : IntegrableOn S (Set.Ioc 0 1))
    (hn : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 ≤ H x) (sn : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 ≤ S x)
    (hb : X*(∫ x in Set.Ioc (0:ℝ) 1, H x) ≤ log X^(-G-10))
    (sb : X*(∫ x in Set.Ioc (0:ℝ) 1, S x) ≤ log X^(-G-10)) :
    ∃ b : ℝ → ℝ, (∀ x, 0 ≤ b x) ∧
      IntegrableOn (fun x => b x^2) (Set.Ioc 0 1) ∧
      X*(∫ x in Set.Ioc (0:ℝ) 1, b x^2) ≤ 18 * log X^(-G-10) ∧
      ∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ h s : ℝ, h^2 ≤ H x → s^2 ≤ S x →
        gaussFront X (primeWidth X G) x + h + s ≤ b x := by
  let f := gaussFront X (primeWidth X G)
  let D := fun x => 3*(f x^2+H x+S x)
  have cn : Continuous f := (smooth_delta_continuous X _).add continuous_const
  have fi : IntegrableOn (fun x => f x^2) (Set.Ioc (0:ℝ) 1) :=
    (cn.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have di : IntegrableOn D (Set.Ioc (0:ℝ) 1) := ((fi.add ih).add is').const_mul 3
  have en : (fun x => (√(D x))^2) =ᵐ[volume.restrict (Set.Ioc (0:ℝ) 1)] D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
      (add_nonneg (add_nonneg (sq_nonneg _) (hn x hx)) (sn x hx)))
  refine ⟨fun x => √(D x),fun _ => sqrt_nonneg _,di.congr en.symm,?_,?_⟩
  · rw [integral_congr_ae en]
    unfold D
    have fi' : IntegrableOn (fun x => f x^2 + H x) (Set.Ioc (0:ℝ) 1) := fi.add ih
    rw [integral_const_mul,integral_add fi' is',integral_add fi ih]
    have h := r.front
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    change X * (∫ x in Set.Ioc (0:ℝ) 1, f x^2) ≤ _ at h
    linarith
  · intro x _ h s hh hs
    apply le_sqrt_of_sq_le
    change (f x + h + s)^2 ≤ 3*(f x^2+H x+S x)
    nlinarith [sq_nonneg (f x-h),sq_nonneg (f x-s),sq_nonneg (h-s)]


end
end GoldbachReview
