import GridShiftMass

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



variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

lemma grid_distant (xp : 1 ≤ X) (gp : 0 < g) (qp : 0 < q) (Qp : 0 < Q)
    {z : ℝ} (S : Finset ℝ) (small : (S.card:ℝ) ≤ X)
    (sep : ∀ i ∈ insert z S, ∀ j ∈ insert z S, i ≠ j → (g:ℝ)^2/(q*Q^2) ≤ |i-j|)
    (nz : z ∉ S) (close : ∀ i ∈ S, |x-z| ≤ |x-i|) :
    ∑ i ∈ S, ((g:ℝ)/q) * (1+X*|x-i|)⁻¹ ≤
      4*(1+log X)*Q^2/X * (1/g) := by
  have l := log_nonneg xp
  have x0 : 0 < X := zero_lt_one.trans_le xp
  have h : (∑ i ∈ Icc 1 S.card, (1:ℝ)/i) ≤ 1+log X := by
    simpa using major_harmonic xp S.card small 0
  have t := grid_harmonic S (by positivity) x0 sep nz close
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_left h (by positivity)))
    (show 0 ≤ (g:ℝ)/q by positivity)).trans ?_
  calc
    _ = 2*(1+log X)*Q^2/X * (1/g) := by field_simp
    _ ≤ _ := by gcongr; norm_num

theorem grid_group (xp : 1 ≤ X) (tp : 0 < T) (Qp : 0 < Q) (Qb : Q^2 ≤ X)
    (qp : 0 < q) (gp : 0 < g) (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℝ)
    (h : ∀ p ∈ S, GridLine q g Q p (v p) ∧ x ∈ minorAway p.1 T (T/(2*X))) :
    ∑ p ∈ S, gridMass q X x p (v p) ≤
      4/(tau q*√T) + 4*(1+log X)*Q^2/X * (1/g) := by
  have x0 := zero_lt_one.trans_le xp
  have l := log_nonneg xp
  have tq := grid_tau_pos qp
  rcases S.eq_empty_or_nonempty with rfl|hne
  · rw [sum_empty]
    positivity
  let U := S.image v
  obtain ⟨z,hz,k⟩ := exists_min_image U (fun i => |x-i|) (hne.image v)
  have sep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → (g:ℝ)^2/(q*Q^2) ≤ |i-j| := by
    intro i hi j hj ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    exact (h p hp).1.sep qp Qp (h u hu).1 ne
  have small : ((U.erase z).card:ℝ) ≤ X := by
    refine (Nat.cast_le.mpr ((card_le_card (erase_subset ..)).trans card_image_le)).trans ?_
    exact (grid_card S (fun p hp =>
      ⟨(h p hp).1.dp,(h p hp).1.bound,(h p hp).1.small⟩) Qp).trans Qb
  have tail := grid_distant xp gp qp Qp (U.erase z) small
    (by rw [insert_erase hz]; exact sep) (notMem_erase _ _)
    (fun i hi => k i (mem_of_mem_erase hi))
  have fiber (y : ℝ) :
      (∑ p ∈ S with v p = y, gridMass q X x p (v p)) ≤ 4/(tau q*√T) ∧
      (∑ p ∈ S with v p = y, gridMass q X x p (v p)) ≤ (g:ℝ)/q * (1+X*|x-y|)⁻¹ := by
    rw [sum_congr (s₁:=S.filter (fun p => v p = y)) rfl
      (g:=fun p => gridMass q X x p y) (fun p hp => by rw [(mem_filter.mp hp).2])]
    apply grid_fiber_weight qp x0 tp gp
    intro p hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    exact ⟨e ▸ (h p m).1,(h p m).2⟩
  have u : ∀ i ∈ S, v i ∈ U := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to u,← add_sum_erase U _ hz]
  exact add_le_add (fiber z).1 ((sum_le_sum (fun i _ => (fiber i).2)).trans tail)

end
end GoldbachReview
