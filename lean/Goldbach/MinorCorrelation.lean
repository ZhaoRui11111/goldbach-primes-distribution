import MinorPolar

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

lemma minor_shift_mem (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) (t : ℝ) :
    MemLp (fun x => U (x+t)) 2 shiftMeasure := by
  apply (memLp_two_iff_integrable_sq_norm
    (um.comp (show Measurable (fun x : ℝ => x+t) by fun_prop)).aestronglyMeasurable).mpr
  simp only [Function.comp_apply,Real.norm_eq_abs,sq_abs]
  exact shift_int (U:=fun x => U x^2) (fun x => by simp only [p x]) (real_L2_square h) t

def minorCorr (U : ℝ → ℝ) (t : ℝ) := ∫ x in shiftDomain, U x * U (x+t)

lemma minor_corr (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) (t : ℝ) :
    HasSum (fun k : ℤ => ‖minorCoeff U k‖^2 * (e (k*t)).re) (minorCorr U t) := by
  refine (minor_polar h (minor_shift_mem um p h t)).congr_fun fun k => ?_
  rw [minor_coeff_shift p,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma minor_modulus (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) {d : ℕ} (dp : 0 < d) (t : ℝ) :
    HasSum (fun k : ℤ => ‖minorCoeff U k‖^2 * (e (k*t)).re *
      (if d ∣ k.natAbs then (d:ℝ)/tau d else 0))
      ((tau d)⁻¹ * ∑ a ∈ range d, minorCorr U (a/(d:ℝ)+t)) := by
  have a := hasSum_sum (s:=range d) (fun a _ => minor_corr um p h (a/(d:ℝ)+t))
  refine (a.mul_left (tau d)⁻¹).congr_fun fun k => ?_
  rw [← mul_sum,← Complex.re_sum]
  have b : (∑ a ∈ range d, e ((k:ℝ)*(a/(d:ℝ)+t))) =
      (if d ∣ k.natAbs then (d:ℂ) else 0) * e (k*t) := by
    have eq := major_integer_orthogonality dp k
    simp only [Int.natCast_dvd] at eq
    rw [← eq,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [← e_add]
    congr 1
    ring
  rw [b]
  by_cases u : d ∣ k.natAbs <;> simp [u]; ring


end
end GoldbachReview
