import RowGrouped

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open MeasureTheory

variable {q d a h j N Q : ℕ} {X T t θ b A G P : ℝ}


/-- This upper bound is independent of the residue chosen in each row. -/
def rowMinorBound (X T t : ℝ) (N q : ℕ) :=
  X^2 / q * ∑ j ∈ range q, ‖mainArcMinorCoeff X T t q j N‖

lemma rowMinorBound_valid (xp : 0 < X) (hq : 0 < q) (T t : ℝ) (N : ℕ) :
    0 ≤ rowMinorBound X T t N q ∧ mainArcMinorErrors T t X N q (rowMinorBound X T t N q) :=
  ⟨mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _),
    fun a _ => mainArcMinor_max hq xp T t a N⟩

lemma rowMinorBound_dual_identity (X θ T t b : ℝ) (w : ℕ → ℝ) (S : Finset ℕ) :
    (∑ n ∈ S, w n * rowError X θ b (rowMinorBound X T t) n) =
    X^2 * ∑ q ∈ moduli X θ, rowModWeight b q *
      ∑ j ∈ range q, ∑ n ∈ S, w n * ‖mainArcMinorCoeff X T t q j n‖ := by
  simp only [rowError,rowMinorBound,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
  unfold rowModWeight tau
  ring

/-- Duality proves the triangle inequality in the finite row space without
    interchanging an N-dependent maximum with the Fourier sum. -/
lemma rowMinorBound_dual (X θ T t b : ℝ) (w : ℕ → ℝ) (S : Finset ℕ) :
    (∑ n ∈ S, w n * rowError X θ b (rowMinorBound X T t) n) ≤
      √(∑ n ∈ S, w n^2) * (X^2 * rowGrouped X T t ⌊X^θ⌋₊ b) := by
  rw [rowMinorBound_dual_identity,mul_left_comm _ (X^2)]
  exact mul_le_mul_of_nonneg_left (rowGrouped_bessel X T t _ b w S) (sq_nonneg _)

lemma row_dual_squared {Y Z : ℝ} (hy : 0 ≤ Y) (h : Y ≤ √Y * Z) : Y ≤ Z^2 := by
  obtain e|p := hy.eq_or_lt
  · exact e.symm.le.trans (sq_nonneg Z)
  have hs := Real.sqrt_pos_of_pos p
  have hl : √Y ≤ Z := (mul_le_mul_iff_right₀ hs).mp (by rw [Real.mul_self_sqrt hy]; exact h)
  exact (Real.sq_sqrt hy).symm.le.trans (pow_le_pow_left₀ hs.le hl 2)

theorem rowMinorBound_square (X θ T t b : ℝ) (S : Finset ℕ) :
    (∑ n ∈ S, rowError X θ b (rowMinorBound X T t) n ^ 2) ≤
      (X^2 * rowGrouped X T t ⌊X^θ⌋₊ b)^2 := by
  refine row_dual_squared (sum_nonneg fun _ _ => sq_nonneg _) ?_
  simpa only [← sq] using rowMinorBound_dual X θ T t b
    (rowError X θ b (rowMinorBound X T t)) S

theorem rowMinorBound_reduction (xp : 0 < X) (θ T t b : ℝ) (S : Finset ℕ) :
    (∑ n ∈ S, rowError X θ b (rowMinorBound X T t) n ^ 2) ≤
      X^3 * (rowWeightMoment ⌊X^θ⌋₊ b * minorForm X θ T t (primeSquare X) (primeSquare X)) := by
  refine (rowMinorBound_square X θ T t b S).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rowGrouped_scaled xp θ T t b) (by positivity : 0 ≤ X^3))
  exact le_of_eq (by ring)

end GoldbachReview
end
