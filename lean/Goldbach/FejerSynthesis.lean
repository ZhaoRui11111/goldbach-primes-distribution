import FejerCoeff

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

lemma fejerMove_expand (xp : 0 < X) (R : ℕ) (hx : x ∈ Set.Icc (0:ℝ) (2*X))
    (hy : y ∈ Set.Icc (0:ℝ) (2*X)) :
    (fejerMove (4*X) x (fejerCap R) y : ℂ) =
      ∑ j ∈ FejerFreq R,
        ((fejerTint R j:ℂ) * e (-(j:ℝ)/(4*X)*y)) / ((4*X:ℝ):ℂ) *
          e ((j:ℝ)/(4*X)*x) := by
  have lp : 0 < 4*X := by positivity
  have h : (x-y)/(4*X) ∈ Set.Icc (-(1/2:ℝ)) (1/2) :=
    ⟨(le_div_iff₀ lp).mpr (by linarith [hx.1,hy.2]),(div_le_iff₀ lp).mpr (by linarith [hx.2,hy.1])⟩
  rw [fejerMove,fejerCap,Set.indicator_of_mem h,Complex.ofReal_div,fejerCore_expand,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [show (j:ℝ)*((x-y)/(4*X)) = -(j:ℝ)/(4*X)*y + j/(4*X)*x by ring,e_add]
  ring

theorem fejer_synthesis (xp : 0 < X) (R : ℕ) (ap : 0 ≤ a) (bu : b ≤ 2*X)
    (hx : x ∈ Set.Icc (0:ℝ) (2*X)) :
    FejerPoly X R (fejerCoeff X R a b) x = (fejerValue (4*X) R a b x:ℂ) := by
  let g := fun (j : ℤ) (y : ℝ) =>
    ((fejerTint R j:ℂ) * e (-(j:ℝ)/(4*X)*y)) / ((4*X:ℝ):ℂ) *
      e ((j:ℝ)/(4*X)*x)
  have i (j : ℤ) (_ : j ∈ FejerFreq R) : IntegrableOn (g j) (Set.Icc a b) :=
    (show Continuous (g j) by unfold g e; fun_prop).integrableOn_Icc
  rw [fejerValue,← integral_complex_ofReal]
  symm
  have eq : Set.EqOn (fun y => (fejerMove (4*X) x (fejerCap R) y:ℂ))
      (fun y => ∑ j ∈ FejerFreq R, g j y) (Set.Icc a b) :=
    fun _ hy => fejerMove_expand xp R hx ⟨ap.trans hy.1,hy.2.trans bu⟩
  rw [setIntegral_congr_fun measurableSet_Icc eq,integral_finsetSum _ i,FejerPoly]
  exact sum_congr rfl fun j _ => by
    unfold g fejerCoeff
    rw [integral_mul_const,integral_div,integral_const_mul]

end
end GoldbachReview
