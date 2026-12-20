import CircleError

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


variable {X x η B σ : ℝ} {q a i : ℕ} [NeZero q]

abbrev ArcFunction := ∀ (q _a : ℕ) [NeZero q], ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ

def circlePart (g : ArcFunction) (X η B σ x : ℝ) : ℝ :=
  ∑ p ∈ arcList X, ∑ k ∈ range (depth X+1),
    (scaleTile X p k).indicator (fun y =>
      if h : NeZero p.1 then
        ‖@g p.1 p.2 h X η (arcOffsetX X p y) (2^k) B σ‖
      else 0) x

lemma circlePart_on (g : ArcFunction) (xp : 1 < X) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hp : (q,a) ∈ arcList X) (t : x ∈ scaleTile X (q,a) i) :
    circlePart g X η B σ x =
      ‖g q a X η (arcOffsetX X (q,a) x) (2^i) B σ‖ := by
  unfold circlePart
  rw [sum_eq_single_of_mem (q,a) hp]
  · rw [sum_eq_single_of_mem i (tile_index xp.le hp t)]
    · rw [Set.indicator_of_mem t,dite_eq_left (show NeZero (q,a).1 from inferInstanceAs (NeZero q))]
    · intro k _ ne
      exact Set.indicator_of_notMem (fun b => ne (tile_unique xp.le hx hp t hp b).2) _
  · intro p m ne
    exact sum_eq_zero fun k _ =>
      Set.indicator_of_notMem (fun b => ne (tile_unique xp.le hx hp t m b).1) _

lemma circlePart_measurable (g : ArcFunction) (X η B σ : ℝ)
    (mg : ∀ (q a : ℕ) [NeZero q], ∀ F : ℝ, Measurable (fun t => g q a X η t F B σ)) :
    Measurable (circlePart g X η B σ) := by
  refine measurable_fun_sum _ fun p _ => measurable_fun_sum _ fun k _ => ?_
  refine Measurable.indicator ?_ (tile_measurable _ _ _)
  split_ifs with h
  · exact ((@mg p.1 p.2 h (2^k)).comp
      (show Measurable (arcOffsetX X p) by unfold arcOffsetX; fun_prop)).norm
  · exact measurable_const

theorem chosen_measurable (X η B σ : ℝ) :
    Measurable (circlePart arcChosenSum X η B σ) := by
  refine circlePart_measurable _ _ _ _ _ fun q a inst F => ?_
  apply arcFold_measurable
  intro r _ u _
  unfold arcPickedAt arcBoxAt arcWindow
  exact measurable_fun_sum _ fun z _ =>
    (continuous_const.mul (continuous_kernel _ _ _ _)).measurable

theorem other_measurable (X η B σ : ℝ) :
    Measurable (circlePart arcOtherSum X η B σ) := by
  refine circlePart_measurable _ _ _ _ _ fun q a inst F => ?_
  apply arcFold_measurable
  intro r _ u _
  unfold arcLeftAt arcRest arcResponse
  exact measurable_fun_sum _ fun _ _ => measurable_fun_sum _ fun _ _ =>
    measurable_fun_sum _ fun _ _ => (continuous_const.mul (continuous_kernel _ _ _ _)).measurable


end
end GoldbachReview
