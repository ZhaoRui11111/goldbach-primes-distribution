import GaussFoldBound

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

namespace GoldbachReview

open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open MeasureTheory

variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X η : ℝ}

lemma gauss_integral_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (D : ℝ)
    (m : ∀ i ∈ s, IntegrableOn (g i) (Set.Ioc 0 1) ∧
      X * (∫ x in Set.Ioc (0:ℝ) 1, g i x) ≤ D) :
    IntegrableOn (fun x => ∑ i ∈ s, g i x) (Set.Ioc 0 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, ∑ i ∈ s, g i x) ≤ s.card * D := by
  refine ⟨integrable_finsetSum _ (fun i h => (m i h).1),?_⟩
  rw [integral_finsetSum _ (fun i h => (m i h).1),mul_sum]
  exact (sum_le_sum (fun i h => (m i h).2)).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem arcFold_integral (xp : 1 < X) (η : ℝ) (g : ℝ → BoxFunc) (D : ℝ)
    (dp : 0 ≤ D) (meas : ∀ r, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X η,
      Measurable (fun x => g x r u))
    (bounds : ∀ r, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X η,
      IntegrableOn (fun x => ‖g x r u‖^2) (Set.Ioc 0 1) ∧
      X * (∫ x in Set.Ioc (0:ℝ) 1, ‖g x r u‖^2) ≤ D) :
    IntegrableOn (fun x => ‖arcFold X η (g x)‖^2) (Set.Ioc 0 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, ‖arcFold X η (g x)‖^2) ≤ foldCost X ^ 2 * D := by
  let H := fun r x => ∑ u ∈ activeSet (slots r) (depth X) X η, ‖g x r u‖^2
  let L := (8*(1+log X))^10
  have lp : 0 ≤ L := by unfold L; positivity
  have column (r : ℕ) (hr : r ∈ range 5) :
      IntegrableOn (H r) (Set.Ioc 0 1) ∧ X * (∫ x in Set.Ioc (0:ℝ) 1, H r x) ≤ L*D := by
    have b := mem_range.mp hr
    have v := gauss_integral_sum (activeSet (slots r) (depth X) X η)
      (fun u x => ‖g x r u‖^2) D (bounds r b)
    exact ⟨v.1,v.2.trans (mul_le_mul_of_nonneg_right (active_count_log (slots_small b) xp η) dp)⟩
  obtain ⟨ih,bh⟩ := gauss_integral_sum (range 5) H (L*D) column
  have a : IntegrableOn (fun x => foldCost X * ∑ r ∈ range 5, H r x) (Set.Ioc 0 1) :=
    ih.const_mul _
  have q := a.mono'
    (((arcFold_measurable g meas).norm.pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact arcFold_sq xp η (g x))
  refine ⟨q,?_⟩
  have p : 0 < X := by linarith
  refine (mul_le_mul_of_nonneg_left
    (integral_mono q a (fun x => arcFold_sq xp η (g x))) p.le).trans ?_
  rw [integral_const_mul,mul_left_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (foldCost_nonneg X)
  refine bh.trans ?_
  rw [card_range,Nat.cast_ofNat,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (5:ℝ) ≤ 1024) lp) dp

end
end GoldbachReview
