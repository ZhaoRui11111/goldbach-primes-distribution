import ShiftCoordinate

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
variable {G δ ν σ A C : ℝ}

def selectedPrice (X D η C W : ℝ) :=
  (log X^C)^(32/31:ℝ) * (shiftBudget X W)^(30/31:ℝ) * (shiftLoss X D η)^(1/31:ℝ)

lemma shiftBudget_nn (xp : 1 < X) (wp : 0 < W) : 0 ≤ shiftBudget X W := by
  have := zero_lt_one.trans xp
  unfold shiftBudget operatorCost
  positivity

theorem shift_selection (xp : 1 < X) (wp : 0 < W) (th : θ ≤ 1/2)
    (ss : s = 1 ∨ s = -1) (tp : 0 < T) (ut : |t| ≤ T/(2*X))
    (hp : 0 < η) (hu : η ≤ 1) (decay : decayAt X W η D)
    {S : Finset SourcePoint} (hs : S ⊆ fullWindow X (2^i) B) (b : SourcePoint → ℂ)
    (moment : (∑ z ∈ S, ‖b z‖^(31/16:ℝ)) ≤ log X^C) :
    shiftForm X θ T t s (fun x => ‖arcOperator (primeCutoff_smooth η) X W B i
      (fun z => if z ∈ S then b z else 0) x‖^2) ≤
      selectedPrice X D η C W * gridCost X T (X^θ)^(1/31:ℝ) := by
  let hw := primeCutoff_smooth η
  obtain ⟨u,h⟩ := shift_vector xp.le th ss T t (fun z => arcOperator hw X W B i (unitSource z))
    (fun _ => arcOperator_measurable ..) (fun _ => operator_integrable hw xp wp _ _ _)
  have rep : shiftRep hw X θ T t s W B i u := h
  have a := shift_family hw (fun v => (primeCutoff_bounds hp hu v).1) xp wp th ss rep hs
  have c (z) (hz : z ∈ S) : ‖u z‖^2 ≤ shiftLoss X D η * gridCost X T (X^θ) := by
    rw [shift_vector_norm xp.le θ T t s (h z)]
    exact shift_coordinate xp wp th ss tp ut decay (hs hz)
  have l := shiftLoss_nn xp.le D η
  have p := gridCost_nonnegative (zero_lt_one.trans xp) T (X^θ)
  rw [← shift_expand_norm hw xp.le rep hs b]
  refine (shift_dual moment (shiftBudget_nn xp wp) (mul_nonneg l p) a c).trans_eq ?_
  rw [mul_rpow l p,← mul_assoc]
  rfl

lemma selected_box (r : GaussReduction X G B δ θ ν σ A C) (th : θ ≤ 1/2)
    (ss : s = 1 ∨ s = -1) (tp : 0 < T) (ut : |t| ≤ T/(2*X))
    {k : ℕ} (hk : k < 5) {u : Indices (slots k)}
    (m : u ∈ activeSet (slots k) (depth X) X (primeWidth X G))
    (fu : (2:ℝ)^i ≤ X^(1/2:ℝ))
    (decay : decayAt X (volumeScale (slots k) (extendIndex u)) (primeWidth X G) D) :
    shiftForm X θ T t s (fun x => ‖gridPickedOp X G B σ i x k u‖^2) ≤
      selectedPrice X D (primeWidth X G) C (volumeScale (slots k) (extendIndex u)) *
      gridCost X T (X^θ)^(1/31:ℝ) := by
  have b := r.boxes (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) fu _ hk _ m
  exact shift_selection r.scale (zero_lt_one.trans_le (volume_one ..)) th ss tp ut
    r.width.1 r.width.2 decay (filter_subset ..) _ b.moment


end
end GoldbachReview
