import CircleSampling
import Mathlib.NumberTheory.DiophantineApproximation.Basic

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


variable {X x : ℝ}

/-- Representatives in [0,1] allow the right endpoint 1/1 as well as 0/1. -/
lemma arc_rational (xp : 1 ≤ X) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ r.den ≤ ⌊√X⌋₊ ∧
      |X*(x-r)| * r.den ≤ √X := by
  have p : 0 < X := by linarith
  have sh : 1 ≤ √X := Real.one_le_sqrt.mpr xp
  let n := ⌊√X⌋₊
  have h : 0 < n := (Nat.one_le_floor_iff _).mpr sh
  obtain ⟨r,a,b⟩ := Real.exists_rat_abs_sub_le_and_den_le x h
  have d := r.den_pos
  have v : 0 < (r.den:ℝ) := by positivity
  have m : |x-r| *r.den ≤ 1/((n:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)] 
    have m₀ := (le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)*r.den)).mp a
    rwa [mul_assoc,mul_comm (r.den:ℝ)]
  have t : |x-r| *r.den < 1 := m.trans_lt (by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(show (0:ℝ) < n by positivity)])
  rw [Rat.cast_def] at t
  have z : |x*r.den-r.num| < 1 := by
    rw [show x*r.den-r.num = (x-(r.num:ℝ)/r.den)*r.den by rw [sub_mul,div_mul_cancel₀ _ v.ne'], abs_mul,abs_of_pos v]
    exact t
  obtain ⟨l,u⟩ := _root_.abs_lt.mp z
  have lo : (-1:ℤ) < r.num := by
    exact_mod_cast (by linarith [mul_nonneg hx.1 v.le] : (-1:ℝ) < r.num)
  have up : r.num < (r.den:ℤ)+1 := by
    exact_mod_cast (by linarith [mul_le_of_le_one_left v.le hx.2] : (r.num:ℝ) < r.den+1)
  refine ⟨r,Rat.num_nonneg.mp (by omega),?_,b,?_⟩
  · have r1 : (r:ℝ) ≤ 1 := by
      rw [Rat.cast_def,div_le_iff₀ v,one_mul]
      exact_mod_cast (show r.num ≤ (r.den:ℤ) by omega)
    exact_mod_cast r1
  · rw [abs_mul,abs_of_pos p,mul_assoc]
    refine (mul_le_mul_of_nonneg_left m p.le).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_one]
    exact (Real.mul_self_sqrt p.le).symm.le.trans
      (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity))

end
end GoldbachReview
