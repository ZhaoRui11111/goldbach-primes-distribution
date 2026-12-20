import GaussWindow
import MajorArithmetic
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.AdditiveNumberTheory.PageExceptionalWeights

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


open LixiangAnalyticNumberTheory.AdditiveNumberTheory
variable {X : ℝ} {Q f : ℕ}

lemma reciprocal_multiples (xp : 1 ≤ X) (ux : (Q:ℝ) ≤ X) (fp : 0 < f) :
    (∑ q ∈ Icc 1 Q with f ∣ q, (f:ℝ)/q) ≤ 1+log X := by
  let D := (Icc 1 Q).filter fun q => f ∣ q
  have e : (∑ q ∈ D, (f:ℝ)/q) = ∑ r ∈ Icc 1 (Q/f), (1:ℝ)/r := by
    refine sum_bij (fun q _ => q/f) ?_ ?_ ?_ ?_
    · intro q h
      obtain ⟨t,d⟩ := mem_filter.mp h
      obtain ⟨l,u⟩ := mem_Icc.mp t
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l d) fp,Nat.div_le_div_right u⟩
    · intro q h r k t
      exact (Nat.div_mul_cancel (mem_filter.mp h).2).symm.trans
        ((congrArg (· * f) t).trans (Nat.div_mul_cancel (mem_filter.mp k).2))
    · intro r hr
      obtain ⟨l,u⟩ := mem_Icc.mp hr
      exact ⟨r*f,mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos l fp,(Nat.le_div_iff_mul_le fp).mp u⟩,dvd_mul_left _ _⟩,
        Nat.mul_div_cancel _ fp⟩
    · intro q h
      have a : 0 < q := (mem_Icc.mp (mem_filter.mp h).1).1
      have d := (mem_filter.mp h).2
      have p : 0 < q/f := Nat.div_pos (Nat.le_of_dvd a d) fp
      rw [div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast Nat.div_mul_cancel d
  rw [show (∑ q ∈ Icc 1 Q with f ∣ q, (f:ℝ)/q) = _ from e]
  simpa using major_harmonic xp (Q/f) ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans ux) 0

lemma totient_multiples (xp : 1 ≤ X) (ux : (Q:ℝ) ≤ X) (fp : 0 < f) :
    (∑ q ∈ Icc 1 Q with f ∣ q, (f:ℝ)/q.totient) ≤ 6*(1+log X)^2 := by
  have lp := log_nonneg xp
  refine le_trans ?_ (show 6*(1+log X)*(1+log X) ≤ 6*(1+log X)^2 by ring_nf; exact le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_multiples xp ux fp) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun q h => ?_
  obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp h).1
  have p : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from l)
  have a := (div_totient_le_six_mul_log (show 0 < q from l)).trans
    (show 6*(1+log q) ≤ 6*(1+log X) by
      linarith [log_le_log p ((Nat.cast_le.mpr u).trans ux)])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ f/q))
  have j : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr l
  apply le_of_eq
  field_simp

end
end GoldbachReview
