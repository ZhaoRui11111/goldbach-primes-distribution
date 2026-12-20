import RowMultiplicity

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open MeasureTheory

variable {q d a h j N Q : ℕ} {X T t θ b A G P : ℝ}


/-- Logarithmic loss D from the arithmetic weights before taking square roots. -/
def rowLossExponent (b : ℝ) : ℕ :=
  2^(⌈b⌉₊+1) + 2^(2*⌈b⌉₊+1)

def rowWeightMoment (Q : ℕ) (b : ℝ) :=
  ∑ d ∈ Icc 1 Q, ∑ _a ∈ rowNumerators d, tau d * rowMultiplicity Q b d ^ 2

lemma rowWeightMoment_nonneg (Q : ℕ) (b : ℝ) : 0 ≤ rowWeightMoment Q b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold tau; positivity

lemma row_weight_identity (hd : 0 < d) (m : ℕ) (z : ℝ) :
    d * (tau d * ((tau d^m / d) * z^(2^m:ℕ))^2) =
      z^(2^(m+1):ℕ) * (tau d^(2*m+1) / d) := by
  have dp : 0 < (d:ℝ) := by positivity
  rw [pow_succ 2 m,pow_mul,pow_add (tau d),mul_comm 2 m,pow_mul]
  field_simp

lemma rowWeightMoment_term (x1 : 1 ≤ X) (qx : (Q:ℝ) ≤ X)
    (hd : 0 < d) (b : ℝ) :
    (∑ _a ∈ rowNumerators d, tau d * rowMultiplicity Q b d ^ 2) ≤
      (1+log X)^(2^(⌈b⌉₊+1):ℕ) * (tau d^(2*⌈b⌉₊+1) / d) := by
  have hc : (rowNumerators d).card ≤ d := (card_filter_le ..).trans_eq (card_range _)
  rw [sum_const,nsmul_eq_mul,← row_weight_identity hd]
  exact mul_le_mul (Nat.cast_le.mpr hc)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rowMultiplicity_nonneg Q b d)
      (rowMultiplicity_bound x1 qx hd b) 2) (by unfold tau; positivity))
    (by unfold tau; positivity) (by positivity)

theorem rowWeightMoment_bound (x1 : 1 ≤ X) (qx : (Q:ℝ) ≤ X) (b : ℝ) :
    rowWeightMoment Q b ≤ (1+log X)^(rowLossExponent b) := by
  have lg := log_nonneg x1
  refine (sum_le_sum (s:=Icc 1 Q) fun d hd =>
    rowWeightMoment_term x1 qx (mem_Icc.mp hd).1 b).trans ?_
  rw [← mul_sum,rowLossExponent,pow_add (1+log X)]
  exact mul_le_mul_of_nonneg_left (major_harmonic x1 Q qx _) (by positivity)

theorem rowWeightMoment_log (x1 : 1 ≤ X) (lg : 1 ≤ log X) (qx : (Q:ℝ) ≤ X) (b : ℝ) :
    rowWeightMoment Q b ≤ 2^(rowLossExponent b) * log X^(rowLossExponent b) := by
  rw [← mul_pow]
  exact (rowWeightMoment_bound x1 qx b).trans
    (pow_le_pow_left₀ (by linarith) (by linarith) _)

end GoldbachReview
end
