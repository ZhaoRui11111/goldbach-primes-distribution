import ShiftColumn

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

variable {R : ℝ → ℝ}

lemma replacement_scalar {a b c d r u : ℝ} (bp : 0 ≤ b) (cp : 0 ≤ c)
    (dp : 0 ≤ d) (rp : 0 ≤ r) (ra : r ≤ a)
    (la : a ≤ 3*(c+r)) (lb : b ≤ 3*(d+u)) :
    a*b ≤ 9*(c*b+a*d+r*u) := by
  nlinarith only [mul_le_mul_of_nonneg_right la bp,mul_le_mul_of_nonneg_left lb rp,
    mul_le_mul_of_nonneg_right ra dp,mul_nonneg cp bp]

lemma shift_compare (xp : 0 ≤ X) (θ T t : ℝ)
    (ui : IntegrableOn U shiftDomain) (per : Function.Periodic U 1)
    (un : ∀ x, 0 ≤ U x) (rm : Measurable R) (rn : ∀ x, 0 ≤ R x)
    (rc : ∀ x, R x ≤ primeSquare X x)
    (b : ∀ x, primeSquare X x ≤ 3*(U x+R x)) :
    minorForm X θ T t (primeSquare X) (primeSquare X) ≤
      9*(minorForm X θ T t U (primeSquare X) + minorForm X θ T t (primeSquare X) U +
        minorForm X θ T t R R) := by
  unfold minorForm
  rw [← mul_add,← mul_add,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ xp
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_add,← mul_add,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold tau; positivity)
  let y := fun x : ℝ => x+(a:ℝ)/d+t
  let K := shiftDomain ∩ minorSet X T d
  have cont : Continuous y := by unfold y; fun_prop
  have sub : K ⊆ Set.Icc (0:ℝ) 1 := Set.inter_subset_left.trans Set.Ioc_subset_Icc_self
  have ui' : IntegrableOn U (Set.Icc (0:ℝ) 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr ui
  have m : IntegrableOn (fun x => U (y x)) (Set.Icc (0:ℝ) 1) := by
    apply (integrableOn_Icc_iff_integrableOn_Ioc).mpr
    simpa only [y,add_assoc] using shift_int per ui ((a:ℝ)/d+t)
  have li : IntegrableOn (fun x => U x * primeSquare X (y x)) K :=
    (ui'.mul_continuousOn ((primeSquare_cont X).comp cont).continuousOn isCompact_Icc).mono_set sub
  have ri : IntegrableOn (fun x => primeSquare X x * U (y x)) K :=
    (m.continuousOn_mul (primeSquare_cont X).continuousOn isCompact_Icc).mono_set sub
  have pi' := minor_integrable X T t d a
  have ci : IntegrableOn (fun x => R x * R (y x)) K := by
    refine Integrable.mono' pi' (rm.mul (rm.comp cont.measurable)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (rn x) (rn (y x)))]
    exact mul_le_mul (rc _) (rc _) (rn _) (sq_nonneg _)
  have lr : IntegrableOn (fun x => U x * primeSquare X (y x) + primeSquare X x * U (y x)) K :=
    li.add ri
  change _ ≤ 9 * ((∫ x in K, U x * primeSquare X (y x)) +
    (∫ x in K, primeSquare X x * U (y x)) + (∫ x in K, R x * R (y x)))
  rw [← integral_add li ri,← integral_add lr ci,← integral_const_mul]
  exact integral_mono pi' ((lr.add ci).const_mul 9)
    (fun x => replacement_scalar (sq_nonneg _) (un x) (un (y x)) (rn x)
      (rc x) (b x) (b (y x)))


end
end GoldbachReview
