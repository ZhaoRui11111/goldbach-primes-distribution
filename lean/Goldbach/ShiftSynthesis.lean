import ShiftVector
import ShiftBasis
import ShiftDual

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
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}

variable {u : SourcePoint → ShiftSpace} {S : Finset SourcePoint}

def shiftRep (hw : ContDiff ℝ ∞ w) (X θ T t s W B : ℝ) (i : ℕ)
    (u : SourcePoint → ShiftSpace) := ∀ z,
      ⇑(u z) =ᵐ[shiftMeasure] fun x =>
        shiftScale X θ T t s x * arcOperator hw X W B i (unitSource z) x

lemma shift_expand_norm (hw : ContDiff ℝ ∞ w) (xp : 1 ≤ X)
    (rep : shiftRep hw X θ T t s W B i u)
    (hs : S ⊆ fullWindow X (2^i) B) (b : SourcePoint → ℂ) :
    ‖∑ z ∈ S, b z • u z‖^2 =
      shiftForm X θ T t s (fun x => ‖arcOperator hw X W B i
        (fun z => if z ∈ S then b z else 0) x‖^2) := by
  refine shift_vector_norm xp θ T t s
    (f:=arcOperator hw X W B i (fun z => if z ∈ S then b z else 0)) ?_
  have m (z) : (⇑(b z • u z)) =ᵐ[shiftMeasure] fun x =>
      b z * (shiftScale X θ T t s x * arcOperator hw X W B i (unitSource z) x) := by
    filter_upwards [Lp.coeFn_smul (b z) (u z),rep z] with x h k
    simp only [h,Pi.smul_apply,smul_eq_mul,k]
  filter_upwards [Lp.coeFn_finsetSum S (fun z => b z • u z),
    ae_all_iff.mpr m,ae_restrict_mem measurableSet_Ioc] with x hx h hx'
  rw [hx,Finset.sum_apply,← basis_sum hw xp W S hs b hx',mul_sum]
  exact sum_congr rfl fun z _ => (h z).trans (mul_left_comm _ _ _)

def shiftBudget (X W : ℝ) := 6*log (2*X)^2 * operatorCost X W

theorem shift_family (hw : ContDiff ℝ ∞ w) (hb : ∀ v, ‖w v‖ ≤ 1)
    (xp : 1 < X) (wp : 0 < W) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (rep : shiftRep hw X θ T t s W B i u)
    (hs : S ⊆ fullWindow X (2^i) B) (b : SourcePoint → ℂ) :
    ‖∑ z ∈ S, b z • u z‖^2 ≤ shiftBudget X W * ∑ z ∈ S, ‖b z‖^2 := by
  let c := fun z => if z ∈ S then b z else 0
  have m := operator8 hw hb xp wp B i c
  rw [intervalIntegral.integral_of_le zero_le_one] at m
  have e : (∑ z ∈ fullWindow X (2^i) B, ‖c z‖^2) = ∑ z ∈ S, ‖b z‖^2 := by
    rw [← sum_subset hs (fun z _ hz => by simp [c,hz])]
    exact sum_congr rfl fun _ hz => by simp [c,hz]
  rw [e] at m
  rw [shift_expand_norm hw xp.le rep hs b,shiftBudget,mul_assoc]
  exact (shift_upper xp.le th ss T t (operator_integrable hw xp wp B i c)
    (fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left m (by positivity))


end
end GoldbachReview
