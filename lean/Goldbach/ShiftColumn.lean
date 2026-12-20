import ShiftFlip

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

lemma primeSquare_mass (xp : 1 ≤ X) :
    X * (∫ x in shiftDomain, primeSquare X x) ≤ 8*log (2*X)^2 := by
  have h := sampling5 xp 0 (Q:=0) (by simp; linarith)
  simpa [primeSquare,fareyMass,intervalIntegral.integral_of_le zero_le_one,shiftDomain]
    using h

lemma shift_column (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (per : Function.Periodic U 1) (hi : IntegrableOn U shiftDomain)
    {K : ℝ} (kp : 0 ≤ K)
    (b : ∀ x ∈ shiftDomain, ∑ p ∈ shifts X θ, shiftProbe X T t s U p x ≤ K) :
    shiftForm X θ T t s U ≤ K * (8*log (2*X)^2) := by
  have m := fun p hp => shift_flip_term (p:=p) xp th ss T t per hi hp
  have ip : IntegrableOn (primeSquare X) shiftDomain :=
    (primeSquare_cont X).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have k : IntegrableOn (fun x => ∑ p ∈ shifts X θ, primeSquare X x *
      shiftProbe X T t s U p x) shiftDomain :=
    integrable_finsetSum _ fun p hp => (m p hp).1
  rw [shift_expand xp th ss T t hi]
  have h : (∑ p ∈ shifts X θ, ∫ x in shiftDomain, shiftTerm X T t s p x * U x) ≤
      K * ∫ x in shiftDomain, primeSquare X x := by
    rw [sum_congr rfl (fun p hp => (m p hp).2.symm),
      ← integral_finsetSum _ (fun p hp => (m p hp).1),← integral_const_mul]
    refine setIntegral_mono_on k (ip.const_mul K) measurableSet_Ioc fun x hx => ?_
    rw [← mul_sum,mul_comm K]
    exact mul_le_mul_of_nonneg_left (b x hx) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h (zero_le_one.trans xp)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (primeSquare_mass xp) kp

lemma shift_upper (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (hi : IntegrableOn U shiftDomain) (nn : ∀ x, 0 ≤ U x) :
    shiftForm X θ T t s U ≤ 6*log (2*X)^2 * (X * ∫ x in shiftDomain, U x) := by
  have h := shift_mul_int xp th ss T t hi
  rw [show 6*log (2*X)^2 * (X * ∫ x in shiftDomain, U x) =
      shiftCap X * ∫ x in shiftDomain, U x by unfold shiftCap; ring,← integral_const_mul]
  exact setIntegral_mono_on h (hi.const_mul _) measurableSet_Ioc fun x _ =>
    mul_le_mul_of_nonneg_right (shiftWeight_bound xp th ss t T x) (nn x)


end
end GoldbachReview
