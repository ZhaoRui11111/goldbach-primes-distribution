import ShiftBasis
import ShiftDecay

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

open LixiangAnalyticNumberTheory.AdditiveNumberTheory

def basisCost (X D η : ℝ) := (6*(1+log X))^2 * coordinateCost D η

lemma basisCost_nn (X D η : ℝ) : 0 ≤ basisCost X D η := by
  unfold basisCost coordinateCost
  positivity

def decayAt (X W η D : ℝ) : Prop := ∀ (j : ℤ) (r : ℝ),
  ‖arcKernel (primeCutoff_smooth η) X W j r‖^2 ≤ coordinateCost D η / (1+|r|)

lemma shift_factor (d : decayAt X W η D)
    {q a : ℕ} [NeZero q] (qu : (q:ℝ) ≤ X) (hz : z.1 ∈ arcSources q) (ξ : ℝ) :
    ‖arcFactor q a z.1 * arcKernel (primeCutoff_smooth η) X W z.2 ξ‖^2 ≤
      basisCost X D η * ((z.1.1:ℝ)/q) * ((q:ℝ)*(1+|ξ|))⁻¹ := by
  have qp := NeZero.pos q
  have ql : 0 < (q:ℝ) := by positivity
  have r := (div_totient_le_six_mul_log qp).trans
    (show 6*(1+log q) ≤ 6*(1+log X) by linarith [log_le_log ql qu])
  have cc : 0 ≤ coordinateCost D η := by unfold coordinateCost; positivity
  have m := pow_le_pow_left₀ (norm_nonneg _) (arcFactor_bound hz a) 2
  rw [div_pow,sq_sqrt (by positivity)] at m
  rw [norm_mul,mul_pow]
  refine (mul_le_mul m (d z.2 ξ) (sq_nonneg _) (by positivity)).trans ?_
  have qt : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr qp
  calc
    _ = ((q:ℝ)/q.totient)^2 * coordinateCost D η * ((z.1.1:ℝ)/q) *
        ((q:ℝ)*(1+|ξ|))⁻¹ := by field_simp
    _ ≤ _ := by
      unfold basisCost
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r 2) cc)
          (by positivity)) (by positivity)

lemma shift_offset (X x t s : ℝ) (p : ℕ × ℕ) {q : ℕ} [NeZero q] (a : ℕ) :
    ∃ n : ℤ, arcOffsetX X (q,a) (periodPoint (x + -turn t s p)) =
      X * ((x + -s*t) - ((n:ℝ)/q - (-s)*((p.2:ℝ)/p.1))) := by
  refine ⟨(a:ℤ) - (1-⌈x + -turn t s p⌉)*q,?_⟩
  unfold arcOffsetX periodPoint turn
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_one]
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [sub_div,mul_div_cancel_right₀ _ qp.ne']
  ring


end
end GoldbachReview
