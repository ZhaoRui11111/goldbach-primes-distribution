import MinorBessel
import MinorDivisors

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


variable {X G B σ ρ ε θ : ℝ} {U : ℝ → ℝ}

def minorEnergy (X θ : ℝ) (U : ℝ → ℝ) (k : ℤ) :=
  X * (‖minorCoeff U k‖^2 * minorDivisor X θ k)

lemma circleR_integrable (X G B σ : ℝ) : IntegrableOn (circleR X G B σ) shiftDomain := by
  have h : IntegrableOn (primeSquare X) shiftDomain :=
    (primeSquare_cont _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine Integrable.mono' h (circleR_measurable ..).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (circleR_nonneg X G B σ x)).le.trans (min_le_left _ _)

lemma minor_dc (xp : 1 ≤ X) (θ G B σ : ℝ) :
    minorEnergy X θ (circleR X G B σ) 0 ≤ 64*log (2*X)^4 * X^(2*θ-1) := by
  have h := zero_lt_one.trans_le xp
  let R := circleR X G B σ
  have z : ‖minorCoeff R 0‖ ≤ 8*log (2*X)^2/X := by
    have p : IntegrableOn (primeSquare X) shiftDomain :=
      (primeSquare_cont _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine (norm_integral_le_of_norm_le p (Eventually.of_forall fun x => ?_)).trans
      ((le_div_iff₀ h).mpr (by rw [mul_comm]; exact primeSquare_mass xp))
    rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (circleR_nonneg ..)]
    exact min_le_left _ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) z 2) (minor_divisor_zero h θ)
    (minor_divisor_nn ..) (by positivity)) h.le).trans_eq ?_
  rw [rpow_sub h,rpow_one,mul_comm 2 θ,rpow_mul h.le,rpow_two]
  field_simp
  ring

lemma minor_mid (ep : 0 < ε) (θ : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (G B σ ρ : ℝ), ∀ S : Finset ℤ,
    (∀ k ∈ S, k ≠ 0 ∧ (k.natAbs:ℝ) ≤ X^(40:ℕ)) →
    X * (∫ x in shiftDomain, circleR X G B σ x ^ 2) ≤ X^(-ρ+ε) →
    IntegrableOn (fun x => circleR X G B σ x ^ 2) shiftDomain →
    (∑ k ∈ S, minorEnergy X θ (circleR X G B σ) k) ≤ X^(θ-ρ+2*ε) := by
  filter_upwards [minor_divisor_middle ep θ,eventually_gt_atTop 0] with X d xp
  intro G B σ ρ S hs sq i
  let R := circleR X G B σ
  have b := (mul_le_mul_of_nonneg_left (minor_bessel (circleR_integrable ..) i S) xp.le).trans sq
  calc
    _ ≤ ∑ k ∈ S, X * (‖minorCoeff R k‖^2 * X^(θ+ε)) := by
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (d k (hs k hk).1 (hs k hk).2) (sq_nonneg _)) xp.le
    _ = (X * ∑ k ∈ S, ‖minorCoeff R k‖^2) * X^(θ+ε) := by rw [← mul_sum,← sum_mul,mul_assoc]
    _ ≤ X^(-ρ+ε) * X^(θ+ε) := mul_le_mul_of_nonneg_right b (by positivity)
    _ = _ := by rw [← rpow_add xp]; congr 1; ring


end
end GoldbachReview
