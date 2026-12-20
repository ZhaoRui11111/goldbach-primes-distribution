import ShiftCap
import ShiftPeriod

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

def shiftForm (X θ T t s : ℝ) (U : ℝ → ℝ) :=
  ∫ x in shiftDomain, shiftWeight X θ T t s x * U x

lemma shift_mul_int (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (hi : IntegrableOn U shiftDomain) :
    IntegrableOn (fun x => shiftWeight X θ T t s x * U x) shiftDomain :=
  Integrable.bdd_mul hi (shiftWeight_meas _ _ _ _ _).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (shiftWeight_nn (zero_le_one.trans xp) _ _ _ _ _)]
      exact shiftWeight_bound xp th ss t T x)

theorem shift_expand (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (hi : IntegrableOn U shiftDomain) :
    shiftForm X θ T t s U =
      X * ∑ p ∈ shifts X θ, ∫ x in shiftDomain, shiftTerm X T t s p x * U x := by
  have nn : 0 < X := zero_lt_one.trans_le xp
  have m (p) (hp : p ∈ shifts X θ) :
      IntegrableOn (fun x => shiftTerm X T t s p x * U x) shiftDomain := by
    apply Integrable.bdd_mul hi (shiftTerm_meas X T t s p).aestronglyMeasurable
      (c:=shiftCap X/X)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (shiftTerm_nn ..),le_div_iff₀ nn,mul_comm]
    exact (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun p => shiftTerm X T t s p x) (fun _ _ => shiftTerm_nn ..) hp)
      nn.le).trans (shiftTerm_cap xp th ss t T x)
  rw [← integral_finsetSum _ m,← integral_const_mul]
  simp only [shiftForm,shiftWeight,mul_assoc,sum_mul]

theorem shift_minor (xp : 1 ≤ X) (th : θ ≤ 1/2) (T t : ℝ)
    (per : Function.Periodic U 1) (hi : IntegrableOn U shiftDomain) :
    minorForm X θ T t U (primeSquare X) = shiftForm X θ T t 1 U ∧
    minorForm X θ T t (primeSquare X) U = shiftForm X θ T t (-1) U := by
  rw [shift_expand xp th (.inl rfl) T t hi,shift_expand xp th (.inr rfl) T t hi,
    shifts_sum,shifts_sum]
  constructor
  · simp_rw [shift_left]
    rfl
  · unfold minorForm
    congr 1
    refine sum_congr rfl fun d hd => sum_congr rfl fun a _ => ?_
    exact (shift_right X T t (p:=(d,a)) (mem_Icc.mp hd).1 per).symm


end
end GoldbachReview
