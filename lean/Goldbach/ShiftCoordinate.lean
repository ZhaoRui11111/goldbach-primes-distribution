import ShiftSample
import ShiftSynthesis
import GridShiftOutcome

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

lemma shift_wrap (X θ T t s : ℝ) (U : ℝ → ℝ) :
    shiftForm X θ T t s (circleWrap U) = shiftForm X θ T t s U := by
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hx => by
    rw [circleWrap,periodPoint_self hx]

lemma shift_wrap_int (hi : IntegrableOn U shiftDomain) :
    IntegrableOn (circleWrap U) shiftDomain :=
  hi.congr_fun (fun _ hx => by rw [circleWrap,periodPoint_self hx]) measurableSet_Ioc

def shiftLoss (X D η : ℝ) := basisCost X D η * (1+log X) * (8*log (2*X)^2)

lemma shiftLoss_nn (xp : 1 ≤ X) (D η : ℝ) : 0 ≤ shiftLoss X D η := by
  have a := basisCost_nn X D η
  have b := log_nonneg xp
  unfold shiftLoss
  positivity

theorem shift_coordinate (xp : 1 < X) (wp : 0 < W) (th : θ ≤ 1/2)
    (ss : s = 1 ∨ s = -1) (tp : 0 < T) (u : |t| ≤ T/(2*X))
    (decay : decayAt X W η D) (m : z ∈ fullWindow X (2^i) B) :
    shiftForm X θ T t s (basisSquare X W η B i z) ≤
      shiftLoss X D η * gridCost X T (X^θ) := by
  have hi : IntegrableOn (basisSquare X W η B i z) shiftDomain :=
    operator_integrable _ xp wp _ _ _
  have gp := gridCost_nonnegative (zero_lt_one.trans xp) T (X^θ)
  have lp := log_pos xp
  have bp := basisCost_nn X D η
  rw [← shift_wrap]
  refine (shift_column xp.le th ss T t (circleWrap_periodic _) (shift_wrap_int hi)
    (K:=basisCost X D η * ((1+log X)*gridCost X T (X^θ))) (by positivity)
    (fun x _ => basis_probes xp th ss tp u decay m x)).trans_eq ?_
  unfold shiftLoss
  ring

/-- Both orientations in the original minor-arc form with the exact gate. -/
theorem coordinate10 (xp : 1 < X) (wp : 0 < W) (th : θ ≤ 1/2)
    (tp : 0 < T) (u : |t| ≤ T/(2*X))
    (decay : decayAt X W η D) (m : z ∈ fullWindow X (2^i) B) :
    let U := circleWrap (basisSquare X W η B i z)
    let K := shiftLoss X D η * gridCost X T (X^θ)
    minorForm X θ T t U (primeSquare X) ≤ K ∧
    minorForm X θ T t (primeSquare X) U ≤ K := by
  have hi : IntegrableOn (basisSquare X W η B i z) shiftDomain :=
    operator_integrable _ xp wp _ _ _
  obtain ⟨f,b⟩ := shift_minor xp.le th T t (circleWrap_periodic _) (shift_wrap_int hi)
  rw [shift_wrap] at f b
  exact ⟨f.trans_le (shift_coordinate xp wp th (.inl rfl) tp u decay m),
    b.trans_le (shift_coordinate xp wp th (.inr rfl) tp u decay m)⟩


end
end GoldbachReview
