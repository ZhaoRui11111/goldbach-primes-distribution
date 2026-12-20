import RecoverSharp
import FejerWeights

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


open scoped ArithmeticFunction.vonMangoldt
variable {X A b θ P B D : ℝ} {N q a R n : ℕ} {I : Set ℝ}

def recoverWeight (j : ℤ) := 2/(1+|(j:ℝ)|)
def recoverFreq (X : ℝ) (j : ℤ) := (j:ℝ)/(4*X)

def weightedMain (N q : ℕ) (f : ℝ → ℂ) :=
  ((singular N / admissibleCount N q:ℝ):ℂ) * ∫ y in (0:ℝ)..N, f y

theorem recover_finite (X : ℝ) (N q a R : ℕ) (c : ℤ → ℂ) :
    weightedColumn N q a (FejerPoly X R c) - weightedMain N q (FejerPoly X R c) =
      ∑ j ∈ FejerFreq R, c j *
        (fullLambda N q a (recoverFreq X j) - fullPrediction N q (recoverFreq X j)) := by
  have h (j : ℤ) (_ : j ∈ FejerFreq R) : IntervalIntegrable
      (fun y : ℝ => c j * e ((j:ℝ)/(4*X)*y)) volume 0 (N:ℝ) := by
    apply Continuous.intervalIntegrable
    unfold e
    fun_prop
  simp only [weightedColumn,weightedMain,FejerPoly,mul_sub,fullLambda,fullPrediction,
    recoverFreq,intervalIntegral.integral_finsetSum h,intervalIntegral.integral_const_mul,
    mul_sum,sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun n _ => by ring
  · exact sum_congr rfl fun j _ => by ring

theorem recover_poly_error {c : ℤ → ℂ} {E : ℤ → ℕ → ℕ → ℝ}
    (ec : ∀ j ∈ FejerFreq R, ‖c j‖ ≤ recoverWeight j)
    (he : ∀ j ∈ FejerFreq R, fullErrors (recoverFreq X j) X N q (E j N q))
    (ha : admissible N q a) :
    ‖weightedColumn N q a (FejerPoly X R c) - weightedMain N q (FejerPoly X R c)‖ ≤
      ∑ j ∈ FejerFreq R, recoverWeight j * E j N q := by
  rw [recover_finite]
  refine norm_sum_le_of_le _ fun j hj => ?_
  rw [norm_mul]
  exact mul_le_mul (ec j hj) (he j hj a ha) (norm_nonneg _) ((norm_nonneg _).trans (ec j hj))

lemma recover_density (hp : 0 < N) (hq : 0 < q) (ev : Even N) :
    ‖((singular N / admissibleCount N q:ℝ):ℂ)‖ ≤ mainArcScale N q := by
  rw [← mainArcCoeff_recover hp hq ev,norm_mul,norm_div,norm_pow,Complex.norm_natCast,
    Complex.norm_natCast,mainArcScale]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_tsum_le_tsum_norm (mainArcCoeff_abs hp q)).trans
    (Summable.tsum_le_tsum (fun l => ?_) (mainArcCoeff_abs hp q) (mainArcRankin_sum hp))
  by_cases h : l = 0
  · simp [h,mainArcRankin]
  exact (mainArcCoeff_norm N q l).trans (le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)))

lemma recover_scale (hp : 0 < N) (hq : 0 < q) :
    1 / (q:ℝ) ≤ mainArcScale N q := by
  have c : 1 ≤ mainArcH N := by
    have u := (mainArcRankin_sum hp).sum_le_tsum {1} (fun n _ => mainArcRankin_nonneg N n)
    simpa [mainArcRankin,(mainArcCoeff_mult N 1).map_one,mainArcH] using u
  have s : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hl : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ (q:ℝ)/(q.totient:ℝ)^2) c)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← sq]
  exact pow_le_pow_left₀ s.le hl _

end
end GoldbachReview
