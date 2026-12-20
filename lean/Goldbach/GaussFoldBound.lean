import GaussTruncation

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

def foldCost (X : ℝ) := 1024*(8*(1+log X))^10

lemma foldCost_nonneg (X : ℝ) : 0 ≤ foldCost X := by unfold foldCost; positivity

lemma five_norm_sq (a b c d f : ℂ) (M : ℝ) (u : 0 ≤ M)
    (ha : ‖a‖^2 ≤ M) (hb : ‖b‖^2 ≤ M) (hc : ‖c‖^2 ≤ M)
    (hd : ‖d‖^2 ≤ M) (hf : ‖f‖^2 ≤ M) :
    ‖5*a - 10*b + 10*c - 5*d + f‖^2 ≤ 1024*M := by
  have h : ‖5*a - 10*b + 10*c - 5*d + f‖ ≤ 32*√M := by
    refine (norm_add_le ..).trans ?_
    refine (add_le_add (norm_sub_le ..) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (norm_sub_le ..) le_rfl) le_rfl) le_rfl).trans ?_
    simp only [norm_mul]
    norm_num
    linarith [le_sqrt_of_sq_le ha,le_sqrt_of_sq_le hb,le_sqrt_of_sq_le hc,
      le_sqrt_of_sq_le hd,le_sqrt_of_sq_le hf,sqrt_nonneg M]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by rw [mul_pow,sq_sqrt u]; ring)

lemma fold_column_sq (xp : 1 < X) (η : ℝ) (g : BoxFunc) (r : ℕ) (hr : r < 5) :
    ‖∑ u ∈ activeSet (slots r) (depth X) X η, g r u‖^2 ≤
      (8*(1+log X))^10 *
        ∑ k ∈ range 5, ∑ u ∈ activeSet (slots k) (depth X) X η, ‖g k u‖^2 := by
  let S := activeSet (slots r) (depth X) X η
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun u => ‖g r u‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (g r)) 2).trans (h.trans ?_)
  refine mul_le_mul (active_count_log (slots_small hr) xp η) ?_ (by positivity) (by positivity)
  exact single_le_sum (f:=fun k => ∑ u ∈ activeSet (slots k) (depth X) X η, ‖g k u‖^2)
    (fun _ _ => by positivity) (mem_range.mpr hr)

theorem arcFold_sq (xp : 1 < X) (η : ℝ) (g : BoxFunc) :
    ‖arcFold X η g‖^2 ≤ foldCost X *
      ∑ r ∈ range 5, ∑ u ∈ activeSet (slots r) (depth X) X η, ‖g r u‖^2 := by
  have h := fold_column_sq xp η g
  rw [foldCost,mul_assoc]
  exact five_norm_sq _ _ _ _ _ _ (by positivity) (h 0 (by decide))
    (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))

theorem arcFold_measurable (g : ℝ → BoxFunc)
    (meas : ∀ r, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X η,
      Measurable (fun x => g x r u)) :
    Measurable (fun x => arcFold X η (g x)) := by
  have h (r : ℕ) (hr : r < 5) :
      Measurable (fun x => ∑ u ∈ activeSet (slots r) (depth X) X η, g x r u) :=
    measurable_fun_sum _ (meas r hr)
  have t₀ := h 0 (by decide)
  have t₁ := h 1 (by decide)
  have t₂ := h 2 (by decide)
  have t₃ := h 3 (by decide)
  have t₄ := h 4 (by decide)
  unfold arcFold
  exact ((((t₀.const_mul 5).sub (t₁.const_mul 10)).add
    (t₂.const_mul 10)).sub (t₃.const_mul 5)).add t₄

end
end GoldbachReview
