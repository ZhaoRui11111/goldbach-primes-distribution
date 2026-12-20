import ArcFourthIBP

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open LixiangAnalyticNumberTheory.SieveMethods
open Real
variable {a b da db h v : ℝ → ℂ} {A B L : ℝ}


def arcShape (r x : ℝ) := r * exp (32*(x-2))
def arcPhase (j : ℤ) (r x : ℝ) := -(j:ℝ)*(x-2) + arcShape r x
def arcGradient (j : ℤ) (r x : ℝ) := freq (-(j:ℝ) + 32*arcShape r x)
def arcAccel (r x : ℝ) := freq (32*(32*arcShape r x))
def arcJerk (r x : ℝ) := freq (32*(32*(32*arcShape r x)))

lemma arcShape_deriv (r x : ℝ) : HasDerivAt (arcShape r) (32*arcShape r x) x := by
  have p := (((hasDerivAt_id' x).sub_const 2).const_mul 32).exp.const_mul r
  unfold arcShape
  convert p using 1
  ring

lemma arcPhase_deriv (j : ℤ) (r x : ℝ) :
    HasDerivAt (arcPhase j r) (-(j:ℝ) + 32*arcShape r x) x := by
  have t := (((hasDerivAt_id' x).sub_const 2).const_mul (-(j:ℝ))).add (arcShape_deriv r x)
  rw [mul_one] at t
  exact t

lemma arc_freq_deriv {g : ℝ → ℝ} {x y : ℝ} (t : HasDerivAt g y x) :
    HasDerivAt (fun t => freq (g t)) (freq y) x :=
  (t.const_mul (2*π)).ofReal_comp.mul_const Complex.I

lemma arc_gradient (j : ℤ) (r : ℝ) : Weight (arcGradient j r) (arcAccel r) := by
  refine ⟨fun x _ => arc_freq_deriv (((arcShape_deriv r x).const_mul 32).const_add (-(j:ℝ))),?_⟩
  unfold arcAccel freq arcShape
  fun_prop

lemma arc_accel (r : ℝ) : Weight (arcAccel r) (arcJerk r) := by
  refine ⟨fun x _ => arc_freq_deriv (((arcShape_deriv r x).const_mul 32).const_mul 32),?_⟩
  unfold arcJerk freq arcShape
  fun_prop

lemma arc_tone (j : ℤ) (r : ℝ) :
    Weight (fun x => e (arcPhase j r x)) (fun x => e (arcPhase j r x) * arcGradient j r x) := by
  constructor
  · intro x _
    have t := (((arcPhase_deriv j r x).const_mul (2*π)).ofReal_comp.mul_const Complex.I).cexp
    simp only [arcGradient,e,freq,Complex.ofReal_mul,Complex.ofReal_ofNat] at t ⊢
    exact t
  · unfold e arcPhase arcGradient freq arcShape
    fun_prop

lemma arc_freq_upper (y : ℝ) : ‖freq y‖ ≤ 8*|y| := by
  rw [freq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _)

lemma arc_gradient_bounds {j : ℤ} {r x : ℝ} (hx : x ∈ compactRange)
    (l : 64*|r| * exp 64 ≤ |(j:ℝ)|) :
    |(j:ℝ)|/2 ≤ ‖arcGradient j r x‖ ∧
    ‖arcAccel r x‖ ≤ 8192*(|(j:ℝ)|/2) ∧ ‖arcJerk r x‖ ≤ 8192*(|(j:ℝ)|/2) := by
  have p : |32*arcShape r x| ≤ |(j:ℝ)|/2 := by
    rw [arcShape,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (by norm_num : (0:ℝ)<32)]
    have m : exp (32*(x-2)) ≤ exp 64 := exp_le_exp.mpr (by linarith [hx.2])
    nlinarith [mul_le_mul_of_nonneg_left m (abs_nonneg r)]
  refine ⟨le_trans ?_ (freq_norm _),le_trans (arc_freq_upper _) ?_,le_trans (arc_freq_upper _) ?_⟩
  · have e := abs_sub (-(j:ℝ)+32*arcShape r x) (32*arcShape r x)
    rw [add_sub_cancel_right,abs_neg] at e
    linarith
  · rw [abs_mul 32,abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith [abs_nonneg (j:ℝ)]
  · rw [abs_mul 32,abs_mul 32,abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith

end
end GoldbachReview
