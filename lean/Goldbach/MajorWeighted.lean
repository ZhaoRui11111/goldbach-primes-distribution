import MajorDiscrepancy
import Target

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.PrimeDistribution

variable {q a N s : ℕ} {x y X θ b A B P : ℝ}


/-- Arbitrary real powers of tau, all moduli, and all real prefixes. -/
theorem major_BV_weighted (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P) (b A : ℝ) :
    ∀ᶠ x : ℝ in atTop, (∑ q ∈ Icc 1 ⌊x^θ*(log x)^P⌋₊,
      tau q^b * maximalPsiAPError x q) ≤ x/log x^A := by
  let k := ⌈2*b+1⌉₊
  obtain ⟨C,_,h⟩ := majorLoss_bound k
  filter_upwards [major_BV_range tp tu pp (B:=0) le_rfl,eventually_ge_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),h,
    major_delta_BV tp tu pp (C+2*A)] with x r x1 lg u t
  have n : (⌊x^θ*(log x)^P⌋₊:ℝ) ≤ x :=
    (Nat.floor_le (zero_le_one.trans r.1)).trans r.2.2
  refine major_weighted_transfer x1 lg n (maximalPsiAPError x) ?_ ?_
    (Nat.le_ceil (2*b+1)) u.2 t
  · intro q hq
    exact major_delta_nonneg (zero_le_one.trans x1) (mem_Icc.mp hq).1
  · intro q hq
    exact major_delta_trivial lg (mem_Icc.mp hq).1 ((Nat.cast_le.mpr (mem_Icc.mp hq).2).trans n)

lemma major_total_sub {Q R : ℝ} (p : Q ≤ R) (xp : 0 ≤ x) (b : ℝ) :
    (∑ q ∈ Icc 1 ⌊Q⌋₊, tau q^b * maximalPsiAPError x q) ≤
    ∑ q ∈ Icc 1 ⌊R⌋₊, tau q^b * maximalPsiAPError x q := by
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono p)) ?_
  intro q hq _
  have u := (mem_Icc.mp hq).1
  exact mul_nonneg (rpow_nonneg (zero_le_one.trans (tau_ge_one_major u)) _)
    (major_delta_nonneg xp u)

def majorDelta (X : ℝ) (q : ℕ) := maximalPsiAPError (2*X) q

theorem major_BV_total (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P) (b : ℝ) (ap : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, (∑ q ∈ Icc 1 ⌊X^θ*(log X)^P⌋₊,
      tau q^b * majorDelta X q) ≤ X/log X^A := by
  have grow : Tendsto (fun X : ℝ => 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [grow.eventually (major_BV_weighted tp tu pp b (A+1)),
    eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
    with X h x1 lg
  have xp : 0 < X := by linarith
  have x2 : X ≤ 2*X := by linarith
  have l := log_le_log xp x2
  have lp : 0 < log X := by linarith
  have lq : 0 < log (2*X) := lp.trans_le l
  have sub : X^θ*(log X)^P ≤ (2*X)^θ*(log (2*X))^P :=
    mul_le_mul (rpow_le_rpow xp.le x2 tp) (rpow_le_rpow lp.le l pp)
      (by positivity) (by positivity)
  refine ((major_total_sub sub (by positivity : 0 ≤ 2*X) b).trans h).trans ?_
  rw [rpow_add_one lq.ne',div_le_div_iff₀ (by positivity) (by positivity)]
  exact (show 2*X*log X^A = X*(log X^A*2) by ring).le.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (rpow_le_rpow lp.le l ap) (lg.trans l)
      (by norm_num) (by positivity)) xp.le)

lemma major_BV_subsum (xp : 0 < X) (bp : 0 ≤ b)
    (sp : 1 ≤ s) (su : (s:ℝ) ≤ (log X)^P) (θ : ℝ) :
    (∑ q ∈ moduli X θ, tau q^b * majorDelta X (q*s)) ≤
    ∑ l ∈ Icc 1 ⌊X^θ*(log X)^P⌋₊, tau l^b * majorDelta X l := by
  let S := moduli X θ
  let f := fun q : ℕ => q*s
  let g := fun l => tau l^b * majorDelta X l
  have sub : S.image f ⊆ Icc 1 ⌊X^θ*(log X)^P⌋₊ := by
    intro l hl
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
    obtain ⟨p,t⟩ := mem_Icc.mp hq
    refine mem_Icc.mpr ⟨Nat.mul_pos p sp,Nat.le_floor ?_⟩
    dsimp [f]
    rw [Nat.cast_mul]
    exact mul_le_mul ((Nat.cast_le.mpr t).trans (Nat.floor_le (by positivity))) su
      (Nat.cast_nonneg _) (by positivity)
  have inj : Set.InjOn f S := fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right sp e
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=g) sub ?_)
  · rw [sum_image inj]
    refine sum_le_sum fun q hq => ?_
    have p := (mem_Icc.mp hq).1
    have e : 0 < q*s := Nat.mul_pos p sp
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (zero_le_one.trans (tau_ge_one_major p))
        (tau_mono (Nat.dvd_mul_right _ _) e) bp)
      (major_delta_nonneg (by positivity : 0 ≤ 2*X) e)
  · intro q hq _
    have p := (mem_Icc.mp hq).1
    exact mul_nonneg (rpow_nonneg (zero_le_one.trans (tau_ge_one_major p)) _)
      (major_delta_nonneg (by positivity : 0 ≤ 2*X) p)

/-- Weighted maximal BV on each fixed multiple, uniform in the multiplier
    up to an arbitrary fixed logarithmic power. Both A and P are independent. -/
theorem major_BV_fixed (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P)
    (bp : 0 ≤ b) (ap : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ (log X)^P →
      (∑ q ∈ moduli X θ, tau q^b * majorDelta X (q*s)) ≤ X/log X^A := by
  filter_upwards [major_BV_total tp tu pp b ap,eventually_gt_atTop 1] with X h x1
  intro s sp su
  exact (major_BV_subsum (by linarith) bp sp su θ).trans h

end GoldbachReview
end
