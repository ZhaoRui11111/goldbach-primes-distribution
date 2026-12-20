import ArcFourthPhase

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


variable {w : ℝ → ℂ} {X W D t : ℝ} {j : ℤ}

def arcShift (w : ℝ → ℂ) (X W y : ℝ) := logTest w X W (y-2)

lemma arcShift_zero (w : ℝ → ℂ) (X W : ℝ) : Vanish (arcShift w X W) :=
  ⟨logTest_support _ _ _ (by norm_num),logTest_support _ _ _ (by norm_num)⟩

lemma arcShift_deriv_zero (p : ArcTwo (arcShift w X W) D) :
    Vanish p.d := by
  have top (x : ℝ) (hx : x ∈ compactRange) (u : 1/2 < |x-2|) : p.d x = 0 := by
    have h : arcShift w X W =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isOpen_lt (continuous_const (y:=(1/2:ℝ)))
        (show Continuous (fun y : ℝ => |y-2|) by fun_prop)).mem_nhds u] with y hy
      exact logTest_support _ _ _ (le_of_lt hy)
    exact (p.w.slope x hx).unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq h)
  constructor
  · exact top _ (by constructor <;> norm_num) (by norm_num)
  · exact top _ (by constructor <;> norm_num) (by norm_num)

lemma arcKernel_osc (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) (t : ℝ) :
    arcKernel hw X W j t =
      arcOsc (arcShift w X W) (fun x => e (arcPhase j (t*(W/X)) x)) := by
  rw [arcKernel_integral,← integral_sub_right_eq_self _ (2:ℝ),arcOsc,
      intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 4),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [arcShift,arcPhase,arcShape,e_add,Int.cast_neg,mul_assoc]
  · intro x hx
    rw [arcShift,logTest_support,zero_mul]
    rw [Set.mem_Ioc] at hx
    by_contra! h
    have z := _root_.abs_lt.mp h
    exact hx ⟨by linarith,by linarith⟩

/-- Quadratic nonstationary decay for every offset t in the high frequency range.
    The C² bound D is imposed only on the translated, non-oscillatory weight. -/
theorem arcKernel_high (hw : ContDiff ℝ ∞ w) (p : ArcTwo (arcShift w X W) D)
    (jp : 1 ≤ |(j:ℝ)|) (high : 64*|t*(W/X)| * exp 64 ≤ |(j:ℝ)|) :
    ‖arcKernel hw X W j t‖ ≤ 2^67*D / (j:ℝ)^2 := by
  have l : 0 < |(j:ℝ)|/2 := by linarith
  have low := fun x (hx : x ∈ compactRange) => (arc_gradient_bounds hx high).1
  let inv := arc_inverse (arc_gradient j (t*(W/X))) (arc_accel _)
    l low (fun _ hx => (arc_gradient_bounds hx high).2)
  have nz x hx := norm_pos_iff.mp (l.trans_le (low x hx))
  rw [arcKernel_osc]
  refine (arc_twice p (arcShift_zero _ _ _) (arcShift_deriv_zero p) (arc_tone j _)
    (fun _ => norm_e _) inv nz).trans_eq ?_
  rw [div_pow,div_pow,sq_abs]
  ring

end
end GoldbachReview
