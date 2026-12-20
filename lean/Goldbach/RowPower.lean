import RowWeightMoment

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open MeasureTheory

variable {q d a h j N Q : ℕ} {X T t θ b A G P : ℝ}


/-- Positive integral on the actual minor set. In particular enlarging the set
    will only be used after Bessel has eliminated the complex phase. -/
def rowPower (X T t : ℝ) (q j : ℕ) :=
  ∫ x in Set.Ioc (0:ℝ) 1 ∩ minorSet X T q,
    primeSquare X x * primeSquare X (x + (j:ℝ)/q + t)

lemma rowPower_nonneg (X T t : ℝ) (q j : ℕ) :
    0 ≤ rowPower X T t q j :=
  integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma rowPower_reduction (hq : 0 < q) (hd : d ∣ q) (X T t : ℝ) (a : ℕ) :
    rowPower X T t q (a*(q/d)) ≤ rowPower X T t d a := by
  unfold rowPower
  simp_rw [row_fraction_eq hq hd a]
  exact setIntegral_mono_set (minor_integrable X T t d a)
    (ae_of_all _ (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (ae_of_all _ (fun _ h => ⟨h.1,minor_mono hq hd h.2⟩))

lemma rowPower_bessel (hq : 0 < q) (X T t : ℝ) (w : ℕ → ℝ) (S : Finset ℕ) :
    (∑ j ∈ range q, ∑ n ∈ S, w n * ‖mainArcMinorCoeff X T t q j n‖) ≤
      √(∑ n ∈ S, w n ^ 2) *
        ∑ d ∈ q.divisors, ∑ a ∈ rowNumerators d, √(rowPower X T t d a) := by
  rw [row_fraction_sum hq,mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt S w
    (fun n => ‖mainArcMinorCoeff X T t q (a*(q/d)) n‖)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    ((mainArcMinor_bessel X T t q (a*(q/d)) S).trans
      (rowPower_reduction hq (Nat.dvd_of_mem_divisors hd) X T t a))) (Real.sqrt_nonneg _)

def rowGrouped (X T t : ℝ) (Q : ℕ) (b : ℝ) :=
  ∑ d ∈ Icc 1 Q, ∑ a ∈ rowNumerators d,
    rowMultiplicity Q b d * √(rowPower X T t d a)

lemma rowGrouped_nonneg (X T t : ℝ) (Q : ℕ) (b : ℝ) :
    0 ≤ rowGrouped X T t Q b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (rowMultiplicity_nonneg _ _ _) (Real.sqrt_nonneg _)

lemma rowGrouped_bessel (X T t : ℝ) (Q : ℕ) (b : ℝ) (w : ℕ → ℝ) (S : Finset ℕ) :
    (∑ q ∈ Icc 1 Q, rowModWeight b q *
      ∑ j ∈ range q, ∑ n ∈ S, w n * ‖mainArcMinorCoeff X T t q j n‖) ≤
      √(∑ n ∈ S, w n^2) * rowGrouped X T t Q b := by
  let F := fun d => ∑ a ∈ rowNumerators d, √(rowPower X T t d a)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, √(∑ n ∈ S, w n^2) *
        (rowModWeight b q * ∑ d ∈ q.divisors, F d) := by
      refine sum_le_sum fun q hq => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (rowPower_bessel (mem_Icc.mp hq).1 X T t w S)
        (rowModWeight_nonneg _ _)
    _ = _ := by
      rw [← mul_sum,row_weight_reorder]
      unfold rowGrouped
      simp only [F,mul_sum]

end GoldbachReview
end
