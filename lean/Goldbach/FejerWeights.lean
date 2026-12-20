import FejerBasic

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

lemma fejer_half_sum (rp : 1 ≤ R) (S : Finset ℤ) (h : S ⊆ FejerFreq R)
    (inj : Set.InjOn Int.natAbs (S:Set ℤ)) :
    (∑ j ∈ S, 2/(1+|(j:ℝ)|)) ≤ 2+2*(1+log R) := by
  have ri : 1 ≤ (R:ℝ) := by exact_mod_cast rp
  have sub : S.image Int.natAbs ⊆ insert 0 (Icc 1 R) := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have a := mem_Icc.mp (h hj)
    rw [mem_insert,mem_Icc]
    omega
  have v : (∑ n ∈ Icc 1 R, 1/(n:ℝ)) ≤ 1+log R := by
    simpa using major_harmonic ri R le_rfl 0
  calc
    _ = ∑ n ∈ S.image Int.natAbs, 2/(1+(n:ℝ)) := by
      rw [sum_image inj]
      refine sum_congr rfl fun i _ => ?_
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      simp
    _ ≤ ∑ n ∈ insert 0 (Icc 1 R), 2/(1+(n:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      rw [sum_insert (by simp : (0:ℕ) ∉ Icc 1 R),Nat.cast_zero,add_zero,div_one]
      refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left v (by norm_num)))
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have p : 0 < (i:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hi).1
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left (by norm_num) p (by linarith)

theorem fejer_weight_sum (rp : 1 ≤ R) :
    (∑ j ∈ FejerFreq R, 2/(1+|(j:ℝ)|)) ≤ 10*(1+log R) := by
  rw [← sum_filter_add_sum_filter_not (FejerFreq R) (fun j => 0 ≤ j)]
  refine (add_le_add (fejer_half_sum rp _ (filter_subset _ _) ?_)
    (fejer_half_sum rp _ (filter_subset _ _) ?_)).trans ?_
  rotate_left 2
  · linarith [log_nonneg (by exact_mod_cast rp : 1 ≤ (R:ℝ))]
  all_goals
    intro i hi k hk e
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hk).2
    omega

end
end GoldbachReview
