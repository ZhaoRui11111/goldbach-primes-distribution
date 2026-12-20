import ShiftWeight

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


variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}

abbrev shiftDomain := Set.Ioc (0:ℝ) 1

lemma shift_integral (h : Function.Periodic U 1) (a : ℝ) :
    (∫ x in shiftDomain, U (x+a)) = ∫ x in shiftDomain, U x := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right,zero_add,add_comm 1 a,
    integral_add_one_eq_of_periodic _ h, intervalIntegral.integral_of_le zero_le_one]

lemma minor_period (X T x : ℝ) {d : ℕ} (hd : 0 < d) :
    x+1 ∈ minorSet X T d ↔ x ∈ minorSet X T d := by
  have m := minor_add_iff (x:=x) (T:=T) (r:=T/X) hd (d:ℤ)
  rwa [Int.cast_natCast,div_self (by positivity : (d:ℝ) ≠ 0)] at m

lemma shift_left (X T t : ℝ) (p : ℕ × ℕ) (U : ℝ → ℝ) :
    (∫ x in shiftDomain, shiftTerm X T t 1 p x * U x) =
      (tau p.1)⁻¹ * ∫ x in shiftDomain ∩ minorSet X T p.1,
        U x * primeSquare X (x + (p.2:ℝ)/p.1 + t) := by
  rw [← setIntegral_indicator (show MeasurableSet (minorSet X T p.1) from minor_measurable ..),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  by_cases h : x ∈ minorSet X T p.1 <;>
    simp [shiftTerm,shiftGate,Set.indicator,h,turn,add_assoc]; ring

lemma shift_right (X T t : ℝ) (dp : 0 < p.1) (per : Function.Periodic U 1) :
    (∫ x in shiftDomain, shiftTerm X T t (-1) p x * U x) =
      (tau p.1)⁻¹ * ∫ x in shiftDomain ∩ minorSet X T p.1,
        primeSquare X x * U (x + (p.2:ℝ)/p.1 + t) := by
  let y := (p.2:ℝ)/p.1 + t
  let f := (minorSet X T p.1).indicator (fun x => primeSquare X x * U (x+y))
  have hf : Function.Periodic f 1 := by
    intro x
    simp only [f,Set.indicator,minor_period _ _ _ dp,primeSquare_period X x,
      show x+1+y=x+y+1 by ring,per (x+y)]
  simp_rw [add_assoc]
  rw [← setIntegral_indicator (show MeasurableSet (minorSet X T p.1) from minor_measurable ..),
    ← shift_integral hf (-y),← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  have z : turn t (-1) p = -y := by simp [turn,y]
  by_cases h : x + -y ∈ minorSet X T p.1 <;>
    norm_num [f,shiftTerm,shiftGate,Set.indicator,h,z,mul_assoc]


end
end GoldbachReview
