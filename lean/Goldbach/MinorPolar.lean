import MinorParseval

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

lemma real_L2_square (m : MemLp U 2 shiftMeasure) :
    IntegrableOn (fun x => U x^2) shiftDomain := by
  simpa only [Real.norm_eq_abs,sq_abs,IntegrableOn,shiftMeasure] using
    (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m

lemma minor_coeff_int (h : IntegrableOn U shiftDomain) (k : ℤ) :
    IntegrableOn (fun x => (U x:ℂ)*e (-(k*x))) shiftDomain := by
  have i : IntegrableOn (fun x => (U x:ℂ)) (Set.Icc (0:ℝ) 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr (Integrable.ofReal h)
  exact (i.mul_continuousOn (show ContinuousOn (fun x : ℝ => e (-(k*x))) (Set.Icc 0 1) by
    unfold e; fun_prop) isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

theorem minor_polar {V : ℝ → ℝ} (h : MemLp U 2 shiftMeasure) (m : MemLp V 2 shiftMeasure) :
    HasSum (fun k => (minorCoeff V k * conj (minorCoeff U k)).re)
      (∫ x in shiftDomain, U x * V x) := by
  have f := minor_parseval (m.add h)
  have g := ((f.sub (minor_parseval m)).sub (minor_parseval h)).div_const 2
  have j : IntegrableOn (fun x => U x * V x) shiftDomain := h.integrable_mul m
  have e : ((∫ x in shiftDomain, ((V+U) x)^2) -
      (∫ x in shiftDomain, V x^2) - (∫ x in shiftDomain, U x^2))/2 =
        ∫ x in shiftDomain, U x * V x := by
    have d : IntegrableOn (fun x => V x^2 + U x^2) shiftDomain :=
      (real_L2_square m).add (real_L2_square h)
    simp_rw [show ∀ x, (V+U) x ^ 2 = (V x^2+U x^2)+2*(U x*V x) by
      intro x; rw [Pi.add_apply]; ring]
    rw [integral_add d (j.const_mul 2),integral_const_mul,
      integral_add (real_L2_square m) (real_L2_square h)]
    ring
  rw [e] at g
  refine g.congr_fun fun k => ?_
  have a : minorCoeff (V+U) k = minorCoeff V k + minorCoeff U k := by
    simp only [minorCoeff,Pi.add_apply,Complex.ofReal_add,add_mul]
    exact integral_add (minor_coeff_int (m.integrable (by norm_num)) k)
      (minor_coeff_int (h.integrable (by norm_num)) k)
  rw [a,← Complex.normSq_eq_norm_sq,Complex.normSq_add,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  ring


end
end GoldbachReview
