import ShiftLossLog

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

def pickedSquare (X G B σ : ℝ) := circleWrap (fun x => circleChosen X G B σ x ^ 2)

def ChosenBound (X θ G B σ P : ℝ) : Prop :=
  IntegrableOn (fun x => circleChosen X G B σ x ^ 2) shiftDomain ∧
  let T := log X^P
  ∀ t : ℝ, |t| ≤ T/(2*X) →
    minorForm X θ T t (pickedSquare X G B σ) (primeSquare X) ≤ log X^(-G-10) ∧
    minorForm X θ T t (primeSquare X) (pickedSquare X G B σ) ≤ log X^(-G-10)

theorem chosen21 (gp : 0 ≤ G) (th : θ < 1/2) (cp : 0 ≤ C)
    (r : ∀ᶠ X in atTop, GaussReduction X G B δ θ ν σ A C) :
    ∃ P₀ : ℝ, 4*G < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ᶠ X : ℝ in atTop,
      ChosenBound X θ G B σ P := by
  obtain ⟨D,dp,d⟩ := coordinate_decay
  obtain ⟨L,_,m⟩ := selected_major_log gp dp cp
  have h : ∀ᶠ X : ℝ in atTop, ∀ T t s : ℝ, 0 < T → |t| ≤ T/(2*X) → s = 1 ∨ s = -1 →
      ∀ i : ℕ, (2:ℝ)^i ≤ X^(1/2:ℝ) → ∀ k, k < 5 →
      ∀ u ∈ activeSet (slots k) (depth X) X (primeWidth X G),
        shiftForm X θ T t s (fun x => ‖gridPickedOp X G B σ i x k u‖^2) ≤
          log X^L * gridCost X T (X^θ)^(1/31:ℝ) := by
    filter_upwards [m,r] with X l g
    intro T t s tp ut ss i fu k hk u hu
    have w := (mem_filter.mp hu).2
    have wp : 0 < volumeScale (slots k) (extendIndex u) :=
      zero_lt_one.trans_le (volume_one ..)
    have p := zero_lt_one.trans g.scale
    have decay : decayAt X (volumeScale (slots k) (extendIndex u)) (primeWidth X G) D :=
      fun _ _ => d p wp w.1 w.2 g.width.1 g.width.2
    refine (selected_box g th.le ss tp ut hk hu fu decay).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((selected_major g.scale wp g.width.1 w.1 D C).trans l.2)
      (rpow_nonneg (gridCost_nonnegative p _ _) _)
  obtain ⟨P₀,lb,hp⟩ := grid_shift_outcome th h
  refine ⟨P₀,lb,fun P hP => ?_⟩
  filter_upwards [hp P hP,eventually_gt_atTop 1] with X v xp
  refine ⟨v.1,fun t u => ?_⟩
  have a := shift_minor xp.le th.le (log X^P) t (circleWrap_periodic _) (shift_wrap_int v.1)
  rw [pickedSquare,a.1,a.2,shift_wrap,shift_wrap]
  exact ⟨v.2 t 1 u (.inl rfl),v.2 t (-1) u (.inr rfl)⟩


end
end GoldbachReview
