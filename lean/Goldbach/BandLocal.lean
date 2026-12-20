import BandEndpoint

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter
variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

variable {y G t x : ℝ} {i : ℕ}

def bandBudget (X G D₁ D₂ T : ℝ) :=
  ((depth X:ℝ)+1)*2*bandTotalCost X T *
    (arcLoss X (4*arcLowCost (D₁ / primeWidth X G ^ 2) ^ 4) +
      2 * arcLoss X (arcMellinCost (D₂ / primeWidth X G ^ 5)))

def bandRead (X η F B σ y L R : ℝ) (q a : ℕ) [NeZero q] (t : ℝ) :=
  (Set.Icc L R).indicator (fun u => ‖arcOtherSum q a X η (y*u) F B σ‖^4) t

def bandLocal (X η F B σ y L R : ℝ) (q a : ℕ) [NeZero q] (z x : ℝ) :=
  bandRead X η F B σ y L R q a ((X/y)*(x-z))

lemma band_local_nonneg (X η F B σ y L R : ℝ) (q a : ℕ) [NeZero q] (z x : ℝ) :
    0 ≤ bandLocal X η F B σ y L R q a z x := by
  unfold bandLocal bandRead
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

lemma band_local_int (xp : 0 < X) (yn : y ≠ 0) (η F B σ L R : ℝ)
    (q a : ℕ) [NeZero q] (z : ℝ) : Integrable (bandLocal X η F B σ y L R q a z) := by
  have h : Integrable (bandRead X η F B σ y L R q a) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (((band_other_cont (v:=fun u => y*u) (by fun_prop) a).norm.pow 4).integrableOn_Icc)
  exact ((integrable_comp_mul_left_iff _ (div_ne_zero xp.ne' yn)).mpr h).comp_sub_right z

lemma band_local_area (xp : 0 < X) (η F B σ y L R : ℝ) (q a : ℕ) [NeZero q] (z : ℝ) :
    X * (∫ x, bandLocal X η F B σ y L R q a z x) =
      |y| * ∫ u in Set.Icc L R, ‖arcOtherSum q a X η (y*u) F B σ‖^4 := by
  let h := bandRead X η F B σ y L R q a
  have e := integral_sub_right_eq_self (fun x => h ((X/y)*x)) z (μ:=volume)
  change X * (∫ x, h ((X/y)*(x-z))) = _
  rw [e,Measure.integral_comp_mul_left,inv_div,abs_div,abs_of_pos xp,smul_eq_mul,← mul_assoc,
    show X*(|y|/X) = |y| by field_simp]
  unfold h bandRead
  rw [integral_indicator measurableSet_Icc]

end
end GoldbachReview
