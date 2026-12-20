import TailRest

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



variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}


lemma tail_five (a b c d f : ℂ) (mp : 0 ≤ M)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M)
    (hd : ‖d‖ ≤ M) (hf : ‖f‖ ≤ M) :
    ‖5*a - 10*b + 10*c - 5*d + f‖ ≤ 1024*M := by
  refine (norm_add_le ..).trans ?_
  refine (add_le_add (norm_sub_le ..) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (norm_sub_le ..) le_rfl) le_rfl) le_rfl).trans ?_
  simp only [norm_mul]
  norm_num
  linarith

lemma TailScale.fold_difference (h : TailScale X B) (η : ℝ) (mp : 0 ≤ M)
    (a b : BoxFunc) (cap : ∀ r, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X η,
      ‖a r u - b r u‖ ≤ M) :
    ‖arcFold X η a - arcFold X η b‖ ≤ X*M := by
  let g : BoxFunc := fun r u => a r u - b r u
  have e : arcFold X η a - arcFold X η b = arcFold X η g := by
    apply sub_eq_iff_eq_add.mpr
    rw [← arcFold_add]
    simp only [g,sub_add_cancel]
  have p (r : ℕ) (hr : r < 5) :
      ‖∑ u ∈ activeSet (slots r) (depth X) X η, g r u‖ ≤
        (8*(1+log X))^10 * M := by
    unfold g
    rw [sum_sub_distrib]
    exact tail_sum _ _ _ (active_count_log (slots_small hr) h.scale η) mp (cap r hr)
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.fold mp)
  rw [foldCost,mul_assoc]
  exact tail_five _ _ _ _ _ (by positivity) (p 0 (by decide))
    (p 1 (by decide)) (p 2 (by decide)) (p 3 (by decide)) (p 4 (by decide))

lemma TailScale.other (h : TailScale X B) (fp : 1 ≤ F) (hp : 0 < η) (hu : η ≤ 1)
    (q a : ℕ) [NeZero q] (σ x y : ℝ) :
    ‖arcOtherSum q a X η x F B σ - arcOtherSum q a X η y F B σ‖ ≤ 3*X^7*|x-y| := by
  have p := h.pos
  rw [show 3*X^7*|x-y| = X*(3*X^6*|x-y|) by ring]
  apply h.fold_difference η (by positivity)
  intro r hr u m
  exact h.rest (q:=q) fp (slots_small hr) (mem_filter.mp m).2 hp hu
    (fun i _ => ingredients_kind _ r i) a σ x y

end
end GoldbachReview
