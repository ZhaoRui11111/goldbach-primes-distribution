import BandWeight

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.ExponentialSums (vanDerCorput_integral_second_deriv)
variable {η X W F α r D B : ℝ} {j : ℤ} {w a d : ℝ → ℂ}

lemma band_smooth (h : ContDiff ℝ ∞ a) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n a) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact (contDeriv ih).2.1

lemma band_deriv (h : ContDiff ℝ ∞ a) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n a) (iteratedDeriv (n+1) a x) x := by
  rw [iteratedDeriv_succ]
  exact (contDeriv (band_smooth h n)).1 _

def bandStep (a : ℝ → ℂ) (y : ℝ) := a y * ((32*exp (32*y):ℝ):ℂ)

lemma bandStep_smooth (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (bandStep a) := by
  refine ha.mul (contDiff_iff_contDiffAt.mpr fun x => complex_lift ?_)
  fun_prop

def bandAtom (a : ℝ → ℂ) (m : ℕ) (η α y : ℝ) :=
  a y * iteratedDeriv m (primeCutoff η) (α * exp (32*y))

lemma bandAtom_smooth (ha : ContDiff ℝ ∞ a) (m : ℕ) (η α : ℝ) :
    ContDiff ℝ ∞ (bandAtom a m η α) :=
  ha.mul ((band_smooth (primeCutoff_smooth η) m).comp
    (by fun_prop : ContDiff ℝ ∞ (fun y : ℝ => α * exp (32*y))))

lemma bandAtom_diff (ha : ContDiff ℝ ∞ a) (m : ℕ) (η α : ℝ) :
    deriv (bandAtom a m η α) =
      bandAtom (deriv a) m η α + (fun y => (α:ℂ) * bandAtom (bandStep a) (m+1) η α y) := by
  funext y
  have d := ((hasDerivAt_id' y).const_mul 32).exp.const_mul α
  have g := (band_deriv (primeCutoff_smooth η) m _).scomp y d
  have b := (contDeriv ha).1 y
  have v := (b.mul g).deriv
  simp only [Function.comp_def,Complex.real_smul,Pi.add_apply,bandAtom,bandStep] at v ⊢
  refine v.trans ?_
  push_cast
  ring

lemma bandAtom_rec (ha : ContDiff ℝ ∞ a) (n m : ℕ) (η α y : ℝ) :
    iteratedDeriv (n+1) (bandAtom a m η α) y =
      iteratedDeriv n (bandAtom (deriv a) m η α) y +
      (α:ℂ) * iteratedDeriv n (bandAtom (bandStep a) (m+1) η α) y := by
  have t : ContDiff ℝ n (bandAtom (deriv a) m η α) :=
    (bandAtom_smooth (contDeriv ha).2.1 _ _ _).of_le (by simp)
  have u : ContDiff ℝ n (bandAtom (bandStep a) (m+1) η α) :=
    (bandAtom_smooth (bandStep_smooth ha) _ _ _).of_le (by simp)
  rw [iteratedDeriv_succ',bandAtom_diff ha,iteratedDeriv_add t.contDiffAt
    (contDiff_const.mul u).contDiffAt,iteratedDeriv_const_mul _ u.contDiffAt]

end
end GoldbachReview
