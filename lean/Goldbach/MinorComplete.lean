import MinorCorrelation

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

def completeCorr (X θ t : ℝ) (U : ℝ → ℝ) :=
  X * ∑ d ∈ moduli X θ, (tau d)⁻¹ * ∑ a ∈ range d, minorCorr U (a/(d:ℝ)+t)

theorem minor_complete (xp : 0 < X) (θ T t : ℝ)
    (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) (nn : ∀ x, 0 ≤ U x) :
    minorForm X θ T t U U ≤ completeCorr X θ t U := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => ?_) xp.le
  rw [mul_sum]
  have k : 0 ≤ (tau d)⁻¹ := by unfold tau; positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun a => a.Coprime d) (range d))
    (fun a _ _ => mul_nonneg k (integral_nonneg (fun _ => mul_nonneg (nn _) (nn _)))))
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ k
  simp only [add_assoc]
  exact setIntegral_mono_set (h.integrable_mul (minor_shift_mem um p h _))
    (Eventually.of_forall fun _ => mul_nonneg (nn _) (nn _))
    (Filter.Eventually.of_forall (fun _ hx => hx.1))

theorem spectrum_identity (X θ t : ℝ) (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) :
    HasSum (fun k : ℤ => minorEnergy X θ U k * (e (k*t)).re) (completeCorr X θ t U) := by
  have a := hasSum_sum (s:=moduli X θ)
    (fun d hd => minor_modulus um p h (d:=d) (mem_Icc.mp hd).1 t)
  refine (a.mul_left X).congr_fun fun k => ?_
  rw [minorEnergy,minorDivisor,sum_filter,← mul_sum]
  ring

lemma minor_energy_nn (xp : 0 < X) (θ : ℝ) (U : ℝ → ℝ) (k : ℤ) :
    0 ≤ minorEnergy X θ U k :=
  mul_nonneg xp.le (mul_nonneg (sq_nonneg _) (minor_divisor_nn ..))

lemma minor_energy_cap (xp : 0 < X) (θ T t : ℝ) (um : Measurable U)
    (p : Function.Periodic U 1) (h : MemLp U 2 shiftMeasure) (nn : ∀ x, 0 ≤ U x)
    {D : ℝ} (b : ∀ S : Finset ℤ, ∑ k ∈ S, minorEnergy X θ U k ≤ D) :
    minorForm X θ T t U U ≤ D := by
  refine (minor_complete xp θ T t um p h nn).trans
    (le_of_tendsto (spectrum_identity X θ t um p h) ?_)
  refine Eventually.of_forall fun S => le_trans (sum_le_sum fun k _ => ?_) (b S)
  exact mul_le_of_le_one_right (minor_energy_nn xp θ U k)
    ((Complex.re_le_norm _).trans_eq (norm_e _))


end
end GoldbachReview
