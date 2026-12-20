import CircleOperator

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

variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}

def branchSum (hw : ContDiff ℝ ∞ w) (X W F B : ℝ) (b : SourcePoint → ℂ)
    (q : ℕ) (x : ℝ) := ∑ a ∈ Icc 0 q, ‖branchSeries hw X W (freqRange X F B) b q a x‖^2

lemma shift_series_integrable (hw : ContDiff ℝ ∞ w) (xp : 0 < X) (wp : 0 < W)
    (S : Finset ℤ) (b : SourcePoint → ℂ) {a : ℕ} (h : a ∈ Icc 0 q) :
    Integrable (fun x => ‖branchSeries hw X W S b q a x‖^2) := by
  simp_rw [branch_series_eq]
  exact ((series_integrable hw xp wp S b h).comp_mul_left' xp.ne').comp_sub_right _

lemma branchSum_integrable (hw : ContDiff ℝ ∞ w) (xp : 0 < X) (wp : 0 < W)
    (F B : ℝ) (b : SourcePoint → ℂ) {q : ℕ} (qp : 1 ≤ q) :
    Integrable (branchSum hw X W F B b q) := by
  let inst : NeZero q := ⟨Nat.ne_of_gt qp⟩
  exact integrable_finsetSum _ fun _ h => shift_series_integrable hw xp wp _ b h

lemma shift_series (hw : ContDiff ℝ ∞ w) (xp : 0 < X)
    (S : Finset ℤ) (b : SourcePoint → ℂ) (a : ℕ) :
    X * (∫ x : ℝ, ‖branchSeries hw X W S b q a x‖^2) =
      ∫ t : ℝ, ‖sourceSeries hw X W S b q a t‖^2 := by
  let g := fun t => ‖sourceSeries hw X W S b q a t‖^2
  simp_rw [branch_series_eq]
  change X * (∫ x : ℝ, g (X*(x-(a:ℝ)/q))) = ∫ t : ℝ, g t
  rw [integral_sub_right_eq_self (fun z => g (X*z)),Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr xp),smul_eq_mul,← mul_assoc,mul_inv_cancel₀ xp.ne',one_mul]

theorem branch_sum_bound (hw : ContDiff ℝ ∞ w) (hb : ∀ v, ‖w v‖ ≤ 1)
    (xp : 0 < X) (wp : 0 < W) (F B : ℝ) (b : SourcePoint → ℂ) (q : ℕ) (qp : 1 ≤ q) :
    X * (∫ x : ℝ, branchSum hw X W F B b q x) ≤
      2*(X/W * exp 16) * srcLoss q (windowHeight X F B) b := by
  let inst : NeZero q := ⟨Nat.ne_of_gt qp⟩
  unfold branchSum
  rw [integral_finsetSum _ (fun _ h => shift_series_integrable hw xp wp _ b h),mul_sum]
  simp_rw [shift_series hw xp]
  exact offset_bound hw hb xp wp (freqRange X F B) b q

lemma operator_point (hw : ContDiff ℝ ∞ w) (x1 : 1 < X) (W B : ℝ) (i : ℕ)
    (b : SourcePoint → ℂ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖arcOperator hw X W B i b x‖^2 ≤
    ∑ q ∈ Icc 1 (maxSource X (2^i)), branchSum hw X W (2^i) B b q x := by
  have nn : ∀ q, 0 ≤ branchSum hw X W (2^i) B b q x :=
    fun _ => sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : ∃ p ∈ arcList X, x ∈ scaleTile X p i
  · obtain ⟨p,hp,t⟩ := h
    have l := arcList_iff.mp hp
    have u : (p.1:ℝ) * 2^i ≤ X^(1/2:ℝ) := by rw [← sqrt_eq_rpow]; exact tile_size hp t
    have m : p.1 ∈ Icc 1 (maxSource X (2^i)) :=
      mem_Icc.mpr ⟨l.1.1,Nat.le_floor ((le_div_iff₀ (by positivity)).mpr u)⟩
    rw [on_tile hw x1.le W B i b hx hp t]
    refine le_trans ?_ (single_le_sum (fun q _ => nn q) m)
    exact single_le_sum (f:=fun a => ‖branchSeries hw X W (freqRange X (2^i) B) b p.1 a x‖^2)
      (fun _ _ => sq_nonneg _) (mem_Icc.mpr ⟨Nat.zero_le _,l.2.1⟩)
  · push Not at h
    have z : arcOperator hw X W B i b x = 0 :=
      sum_eq_zero fun p hp => Set.indicator_of_notMem (h p hp) _
    rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun q _ => nn q

end
end GoldbachReview
