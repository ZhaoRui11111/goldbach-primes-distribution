import ShiftedSeries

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
open scoped ArithmeticFunction.zeta

variable {q J N Q : ℕ}


def lineMass (a : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Icc 1 N, ‖a n‖^2

def totalMean (a : ℕ → ℂ) (N J Q : ℕ) :=
  ∑ q ∈ Icc 1 Q, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
    (fun χ => χ.IsPrimitive), meanTime a N J χ

def allConductors (a : ℕ → ℂ) (N J Q : ℕ) :=
  ∑ q ∈ Icc 1 Q, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
    (fun χ => χ.IsPrimitive), ∑ j ∈ Icc (-(J:ℤ)) J, ‖arithSample a N χ j‖^2

lemma totalMean_bound (a : ℕ → ℂ) (N Q : ℕ) (hj : 1 ≤ J) :
    totalMean a N J Q ≤ π^3*((N:ℝ)+Q^2*(J:ℝ))*lineMass a N := by
  have jp : 0 < (J:ℝ) := by exact_mod_cast hj
  refine le_trans (le_of_eq ?_) (hybrid_large_sieve_unweighted a N Q jp)
  refine sum_congr rfl fun q _ => sum_congr rfl fun χ _ => ?_
  rw [meanTime]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold shifted
  congr 2
  refine sum_congr rfl fun n hn => ?_
  rw [zero_sub,logTwist_cpow (mem_Icc.mp hn).1]

lemma slope_mass (a : ℕ → ℂ) {Y R : ℝ}
    (band : ∀ n ∈ Icc 1 N, a n ≠ 0 → |Y-log n| ≤ R) :
    lineMass (slopeCoeffs a Y) N ≤ R^2 * lineMass a N := by
  rw [lineMass,lineMass,mul_sum]
  refine sum_le_sum fun n hn => ?_
  by_cases z : a n = 0
  · simp [slopeCoeffs,z]
  rw [slopeCoeffs,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (band n hn z) 2)
    (sq_nonneg _)

theorem conductor_sampling (a : ℕ → ℂ) (N Q : ℕ) (hj : 1 ≤ J) (Y : ℝ) :
    allConductors a N J Q ≤ 8*(totalMean a N J Q + totalMean (slopeCoeffs a Y) N J Q) := by
  rw [totalMean,totalMean,← sum_add_distrib,mul_sum,allConductors]
  refine sum_le_sum fun q _ => ?_
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun χ _ => sample_to_mean a N hj χ Y

/-- The second inequality of (6) at the manuscript's actual integer
    heights. Centering log n avoids a log N loss in differentiation. -/
theorem conductor_sieve (a : ℕ → ℂ) (Q : ℕ) (hj : 1 ≤ J) {Y R : ℝ}
    (band : ∀ n ∈ Icc 1 N, a n ≠ 0 → |Y-log n| ≤ R) :
    allConductors a N J Q ≤ 8*π^3*(1+R^2)*((N:ℝ)+Q^2*(J:ℝ))*lineMass a N := by
  have t := totalMean_bound a N Q hj
  have u := (totalMean_bound (slopeCoeffs a Y) N Q hj).trans
    (mul_le_mul_of_nonneg_left (slope_mass a band) (by positivity))
  exact (conductor_sampling a N Q hj Y).trans
    ((mul_le_mul_of_nonneg_left (add_le_add t u) (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))

def commonCoeffs (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff)
    (n : ℕ) : ℂ := boxArith s k f c n

theorem common_box_sieve {s : Finset ℕ} (hs : s.card ≤ 10) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) (Q : ℕ) (hj : 1 ≤ J)
    (big : boxCap s k ≤ N) :
    (∑ q ∈ Icc 1 Q, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.IsPrimitive), ∑ j ∈ Icc (-(J:ℤ)) J,
        ‖∏ i ∈ s, (packets c f k i).eval (Additive.ofMul χ,j)‖^2) ≤
      8*π^3*(1+(10*log 2)^2)*((N:ℝ)+Q^2*(J:ℝ))*lineMass (commonCoeffs s k f c) N := by
  refine le_trans (le_of_eq ?_) (conductor_sieve (commonCoeffs s k f c) Q hj
    (Y:=log (volumeScale s k)) ?_)
  · refine sum_congr rfl fun q _ => sum_congr rfl fun χ _ => sum_congr rfl fun j _ => ?_
    rw [← box_transform (N:=N) _ big,sampleTransform,weightedSum_apply,arithSample]
    simp only [commonCoeffs,phase,wave,ch,mul_assoc]
    rfl
  intro n hn nz
  rw [abs_sub_comm]
  exact box_log (c:=c) (f:=f) hs (mem_Icc.mp hn).1 (by simpa [commonCoeffs] using nz)

end
end GoldbachReview
