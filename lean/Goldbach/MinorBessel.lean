import MinorReduction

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

def minorCoeff (U : ℝ → ℝ) (k : ℤ) :=
  ∫ x in shiftDomain, (U x:ℂ) * e (-((k:ℝ)*x))

lemma minorCoeff_inner (hi : IntegrableOn U shiftDomain)
    (S : Finset ℤ) (c : ℤ → ℂ) :
    (∫ x in shiftDomain, (U x:ℂ) * conj (harmonicSum S id c x)) =
      ∑ k ∈ S, minorCoeff U k * conj (c k) := by
  have h : IntegrableOn (fun x => (U x:ℂ)) (Set.Icc (0:ℝ) 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr (Integrable.ofReal hi)
  have a (k : ℤ) : IntegrableOn (fun x => (U x:ℂ) * e (-((k:ℝ)*x)) * conj (c k)) shiftDomain :=
    ((h.mul_continuousOn (show ContinuousOn (fun x : ℝ => e (-((k:ℝ)*x))) (Set.Icc 0 1) by
      unfold e; fun_prop) isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).mul_const _
  simp only [minorCoeff,← integral_mul_const]
  rw [← integral_finsetSum _ (fun k _ => a k)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [harmonicSum,map_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul,← Complex.star_def,← e_neg,id_eq]
  ring

theorem minor_bessel (hi : IntegrableOn U shiftDomain)
    (sq : IntegrableOn (fun x => U x ^ 2) shiftDomain) (S : Finset ℤ) :
    ∑ k ∈ S, ‖minorCoeff U k‖^2 ≤ ∫ x in shiftDomain, U x^2 := by
  let c := minorCoeff U
  let f := harmonicSum S id c
  have h : Continuous f := by unfold f harmonicSum e; fun_prop
  have p : IntegrableOn (fun x => ‖f x‖^2) shiftDomain :=
    (h.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have eq : (∫ x in shiftDomain, ‖f x‖^2) = ∑ k ∈ S, ‖c k‖^2 := by
    simpa only [shiftDomain,zero_add,intervalIntegral.integral_of_le zero_le_one]
      using harmonic_parseval S Function.injective_id c 0
  have v : (∫ x in shiftDomain, (U x:ℂ) * conj (f x)) =
      ((∑ k ∈ S, ‖c k‖^2 : ℝ):ℂ) := by
    rw [minorCoeff_inner hi,Complex.ofReal_sum]
    exact sum_congr rfl fun k _ => by rw [show minorCoeff U k = c k from rfl,
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have a : ‖∫ x in shiftDomain, (U x:ℂ) * conj (f x)‖ ≤
      ∫ x in shiftDomain, (U x ^ 2 + ‖f x‖^2) / 2 := by
    refine norm_integral_le_of_norm_le ((sq.add p).div_const 2)
      (Eventually.of_forall fun x => ?_)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    nlinarith only [sq_nonneg (|U x| - ‖f x‖),sq_abs (U x)]
  rw [v,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),integral_div,
    integral_add sq p,eq] at a
  change ∑ k ∈ S, ‖c k‖^2 ≤ _
  linarith


end
end GoldbachReview
