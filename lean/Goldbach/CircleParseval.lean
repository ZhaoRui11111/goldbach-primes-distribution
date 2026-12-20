import WindowSplit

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
open scoped ArithmeticFunction.zeta


variable {ι : Type*}

def harmonicSum (s : Finset ι) (freq : ι → ℤ) (c : ι → ℂ) (x : ℝ) :=
  ∑ i ∈ s, c i * e (freq i * x)

lemma harmonic_square (s : Finset ι) (freq : ι → ℤ) (c : ι → ℂ) (x : ℝ) :
    (↑(‖harmonicSum s freq c x‖^2):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * e (((freq i - freq j : ℤ):ℝ)*x) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,harmonicSum,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,← Complex.star_def,← e_neg,Int.cast_sub,sub_mul,sub_eq_add_neg,e_add]
  ring

lemma wave_orth (a : ℝ) (m : ℤ) :
    ∫ x in a..(a+1), e (m*x) = if m = 0 then 1 else 0 := by
  refine (integral_add_one_eq_of_periodic (fun x : ℝ => e (m*x)) ?_ a).trans
    (integral_e_int_mul m)
  intro x
  simp only [mul_add,mul_one,e_add_int]

/-- Normalized period one. Integer frequencies may be negative. -/
theorem harmonic_parseval (s : Finset ι) {freq : ι → ℤ} (inj : Function.Injective freq)
    (c : ι → ℂ) (a : ℝ) :
    (∫ x in a..(a+1), ‖harmonicSum s freq c x‖^2) = ∑ i ∈ s, ‖c i‖^2 := by
  classical
  apply Complex.ofReal_injective
  let t := fun (i j : ι) (x : ℝ) => c i * conj (c j) * e (((freq i - freq j : ℤ):ℝ)*x)
  have ht (i j : ι) : Continuous (t i j) := by unfold t e; fun_prop
  have hu (i : ι) : Continuous (fun x => ∑ j ∈ s, t i j x) :=
    continuous_finsetSum s fun j _ => ht i j
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [harmonic_square]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hu i).intervalIntegrable _ _),
    Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (ht i j).intervalIntegrable _ _)]
  simp only [t,intervalIntegral.integral_const_mul,wave_orth,sub_eq_zero,
    inj.eq_iff,mul_ite,mul_one,mul_zero]
  simp [hi,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end
end GoldbachReview
