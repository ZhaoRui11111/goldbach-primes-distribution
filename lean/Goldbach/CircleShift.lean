import ImprovedCircle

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


def periodPoint (x : ℝ) := x + ((1-⌈x⌉ : ℤ):ℝ)
def circleWrap (h : ℝ → ℝ) (x : ℝ) := h (periodPoint x)

lemma periodPoint_mem (x : ℝ) : periodPoint x ∈ Set.Ioc (0:ℝ) 1 := by
  unfold periodPoint
  push_cast
  exact ⟨by linarith [Int.ceil_lt_add_one x],by linarith [Int.le_ceil x]⟩

lemma periodPoint_self {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) : periodPoint x = x := by
  have e : ⌈x⌉ = 1 := Int.ceil_eq_iff.mpr (by simpa using hx)
  simp [periodPoint,e]

lemma circleWrap_measurable {h : ℝ → ℝ} (hm : Measurable h) : Measurable (circleWrap h) :=
  hm.comp (show Measurable periodPoint by unfold periodPoint; fun_prop)

lemma circleWrap_periodic (h : ℝ → ℝ) : Function.Periodic (circleWrap h) 1 := by
  intro x
  unfold circleWrap periodPoint
  rw [Int.ceil_add_one]
  push_cast
  congr 1
  ring

lemma primeWave_shift (X x : ℝ) (n : ℤ) :
    primeWave X (x+n) = primeWave X x := by
  unfold primeWave harmonicSum
  exact sum_congr rfl fun i _ => by
    rw [mul_add,← Int.cast_mul,e_add_int]

lemma circlePart_nonneg (g : ArcFunction) (X η B σ x : ℝ) :
    0 ≤ circlePart g X η B σ x := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Set.indicator_nonneg (fun _ _ => by split <;> positivity) _

def circleR (X G B σ x : ℝ) :=
  min (‖primeWave X x‖^2) (circleWrap (circleOther X G B σ) x ^ 2)

lemma circleR_measurable (X G B σ : ℝ) : Measurable (circleR X G B σ) :=
  (show Continuous (fun x => ‖primeWave X x‖^2) by
    simp_rw [primeWave_eq]; unfold e; fun_prop).measurable.min
    ((circleWrap_measurable (other_measurable X (primeWidth X G) B σ)).pow_const 2)

lemma circle_square {X G B σ : ℝ} {b : ℝ → ℝ}
    (p : ∀ x ∈ Set.Ioc (0:ℝ) 1,
      ‖primeWave X x‖ ≤ b x + circleChosen X G B σ x + circleOther X G B σ x)
    (x : ℝ) :
    ‖primeWave X x‖^2 ≤ 3 * (circleWrap b x ^ 2 +
      circleWrap (circleChosen X G B σ) x ^ 2 + circleR X G B σ x) := by
  let y := periodPoint x
  have h := p y (periodPoint_mem x)
  rw [show primeWave X y = primeWave X x from primeWave_shift X x _] at h
  let c := circleChosen X G B σ y
  let d := circleOther X G B σ y
  change ‖primeWave X x‖^2 ≤ 3 * (b y^2 + c^2 + min (‖primeWave X x‖^2) (d^2))
  rcases le_total (‖primeWave X x‖^2) (d^2) with l|l
  · rw [min_eq_left l]
    nlinarith [sq_nonneg (b y),sq_nonneg c,sq_nonneg ‖primeWave X x‖]
  · rw [min_eq_right l]
    have h' : ‖primeWave X x‖^2 ≤ (b y+c+d)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith only [h',sq_nonneg (b y-c),sq_nonneg (b y-d),sq_nonneg (c-d)]


end
end GoldbachReview
