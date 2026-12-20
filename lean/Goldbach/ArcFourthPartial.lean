import ArcFourthFatou

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Filter
variable {J : ℕ} {X A : ℝ} {h : ℤ → ℝ → ℂ} {μ : Measure ℝ}

lemma arc_outside_ne (j : ArcOutside J) : ((j:ℤ):ℝ) ≠ 0 := by
  have a := arc_outside_abs j
  exact_mod_cast (show (j:ℤ) ≠ 0 by omega)

def arcTailPart (h : ℤ → ℝ → ℂ) (S : Finset (ArcOutside J)) (x : ℝ) :=
  (∑ j ∈ S, ‖h j x‖)^2

lemma arc_tail_part_le (h : ℤ → ℝ → ℂ) (jp : 1 ≤ J) (S : Finset (ArcOutside J)) (x : ℝ) :
    arcTailPart h S x ≤ (2/(J:ℝ)) * ∑ j ∈ S, ((j:ℤ):ℝ)^2 * ‖h j x‖^2 := by
  have r := sum_mul_sq_le_sq_mul_sq S (fun j => 1/((j:ℤ):ℝ)) (fun j => ((j:ℤ):ℝ)*‖h j x‖)
  have e (j : ArcOutside J) : 1/((j:ℤ):ℝ) * (((j:ℤ):ℝ) * ‖h j x‖) = ‖h j x‖ := by
    rw [one_div,inv_mul_cancel_left₀ (arc_outside_ne j)]
  simp only [e,div_pow,one_pow,mul_pow] at r
  exact r.trans (mul_le_mul_of_nonneg_right (arc_inv_both jp S) (by positivity))

lemma arc_tail_part (jp : 1 ≤ J) (xp : 0 < X) (ap : 0 ≤ A)
    (hi : ∀ j : ArcOutside J, Integrable (fun x => ‖h j x‖^2) μ)
    (hb : ∀ j : ArcOutside J, X * (∫ x, ‖h j x‖^2 ∂μ) ≤ A/((j:ℤ):ℝ)^4)
    (S : Finset (ArcOutside J)) :
    Integrable (arcTailPart h S) μ ∧ X * (∫ x, arcTailPart h S x ∂μ) ≤ 4*A/(J:ℝ)^2 := by
  have hm (j : ArcOutside J) : AEMeasurable (fun x => ‖h j x‖) μ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using (hi j).aemeasurable.sqrt
  have hs : AEStronglyMeasurable (fun x => ∑ j ∈ S, ‖h j x‖) μ := by
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty]; exact aestronglyMeasurable_const
    | @insert a S ha ih =>
      simp only [sum_insert ha]
      exact (hm a).aestronglyMeasurable.add ih
  have hSm : AEStronglyMeasurable (arcTailPart h S) μ :=
    (hs.aemeasurable.pow_const 2).aestronglyMeasurable
  have g (j : ArcOutside J) (_hj : j ∈ S) :
      Integrable (fun x => ((j:ℤ):ℝ)^2 * ‖h j x‖^2) μ := (hi j).const_mul _
  have gm : Integrable (fun x => (2/(J:ℝ)) * ∑ j ∈ S, ((j:ℤ):ℝ)^2 * ‖h j x‖^2) μ :=
    (integrable_finsetSum _ g).const_mul _
  have p (x : ℝ) : 0 ≤ arcTailPart h S x := sq_nonneg _
  have i := gm.mono' hSm (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (p x)]
    exact arc_tail_part_le h jp S x)
  refine ⟨i, (mul_le_mul_of_nonneg_left
    (integral_mono i gm (arc_tail_part_le h jp S)) xp.le).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ g]
  simp_rw [integral_const_mul]
  rw [mul_left_comm X,Finset.mul_sum]
  have q (j : ArcOutside J) (_hj : j ∈ S) :
      X * (((j:ℤ):ℝ)^2 * ∫ x, ‖h j x‖^2 ∂μ) ≤ A * (1/((j:ℤ):ℝ)^2) := by
    rw [mul_left_comm X]
    exact (mul_le_mul_of_nonneg_left (hb j) (sq_nonneg _)).trans_eq (by
      have hz := arc_outside_ne j
      field_simp)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum q) (by positivity : 0 ≤ 2/(J:ℝ))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (arc_inv_both jp S) ap)
    (by positivity : 0 ≤ 2/(J:ℝ))).trans_eq (by ring)

end
end GoldbachReview
