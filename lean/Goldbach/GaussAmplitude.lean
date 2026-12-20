import GaussEndpoint
import ArcFourthTail

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

namespace GoldbachReview

open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open MeasureTheory

variable {q a n : ℕ} [NeZero q] {s t : Source}

def stepSlope (r x : ℝ) : ℂ := (↑(32*arcShape r x : ℝ) : ℂ)
def stepBend (r x : ℝ) : ℂ := (↑(32*(32*arcShape r x) : ℝ) : ℂ)

lemma stepSlope_weight (r : ℝ) : Weight (stepSlope r) (stepBend r) := by
  refine ⟨fun x _ => ((arcShape_deriv r x).const_mul 32).ofReal_comp,?_⟩
  unfold stepBend arcShape
  fun_prop

lemma step_comp_weight {w : ℝ → ℂ} (h : ContDiff ℝ ∞ w) (r : ℝ) :
    Weight (fun x => w (arcShape r x)) (fun x => stepSlope r x * deriv w (arcShape r x)) := by
  obtain ⟨m,p,_⟩ := contDeriv h
  constructor
  · intro x _
    simpa only [Function.comp_def,Complex.real_smul,stepSlope]
      using! (m _).scomp x (arcShape_deriv r x)
  · have := p.continuous
    unfold stepSlope arcShape
    fun_prop

def shapeCap : ℝ := 1024 * (3072 * exp 64)

lemma stepSlope_bounds {r x : ℝ} (p : 0 < r) (h : r ≤ 3072) (hx : x ∈ compactRange) :
    ‖stepSlope r x‖ ≤ shapeCap ∧ ‖stepBend r x‖ ≤ shapeCap := by
  have a : 0 ≤ arcShape r x := by unfold arcShape; positivity
  have m : arcShape r x ≤ 3072 * exp 64 :=
    mul_le_mul h (exp_le_exp.mpr (by linarith [hx.2])) (exp_pos _).le (by norm_num)
  simp only [stepSlope,stepBend,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 32*arcShape r x),
    abs_of_nonneg (by positivity : 0 ≤ 32*(32*arcShape r x)),shapeCap]
  constructor <;> linarith

lemma primeCutoff_three :
    ∃ D : ℝ, 0 < D ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ x,
      ‖primeCutoff η x‖ ≤ D/η^2 ∧ ‖deriv (primeCutoff η) x‖ ≤ D/η^2 ∧
        ‖deriv (deriv (primeCutoff η)) x‖ ≤ D/η^2 := by
  obtain ⟨C,p,h⟩ := primeCutoff_derivatives 1
  obtain ⟨E,t,b⟩ := primeCutoff_derivatives 2
  refine ⟨1+C+E,by positivity,fun η hp hu x => ?_⟩
  have a := h η hp x
  have d := b η hp x
  simp only [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero,pow_one] at a d
  refine ⟨(primeCutoff_bounds hp hu x).1.trans ((le_div_iff₀ (by positivity)).mpr ?_),
    a.trans ((div_le_div_iff₀ hp (by positivity)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left (show η^2 ≤ η by nlinarith) p.le])),
    d.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  nlinarith

lemma smooth_arc_two {w : ℝ → ℂ} (h : ContDiff ℝ ∞ w) :
    ∃ D : ℝ, 0 < D ∧ Nonempty (ArcTwo w D) := by
  obtain ⟨p,q,d,b⟩ := contDeriv h
  obtain ⟨p₁,q₁,d₁,b₁⟩ := contDeriv q
  obtain ⟨_,_,d₂,b₂⟩ := contDeriv q₁
  refine ⟨max 1 (max d (max d₁ d₂)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    ⟨⟨_,⟨fun x _ => p x,q.continuous.continuousOn⟩,_,⟨fun x _ => p₁ x,
      q₁.continuous.continuousOn⟩,?_⟩⟩⟩
  intro x hx
  have a : x ∈ wideRange := ⟨by linarith [hx.1],hx.2⟩
  exact ⟨(b x a).trans (by simp),(b₁ x a).trans (by simp),(b₂ x a).trans (by simp)⟩

end
end GoldbachReview
