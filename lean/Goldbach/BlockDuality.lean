import OffDiagonal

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
open scoped ArithmeticFunction.zeta


variable {α β γ : Type*}
def gramEntry (I : Finset α) (t : α → β → ℂ) (c : β → ℂ) (x y : β) :=
  (c x * conj (c y) * ∑ n ∈ I, t n x * conj (t n y)).re

lemma gram_identity (I : Finset α) (W : Finset β) (t : α → β → ℂ) (c : β → ℂ) :
    (∑ n ∈ I, ‖∑ x ∈ W, c x*t n x‖^2) =
    ∑ x ∈ W, ∑ y ∈ W, gramEntry I t c x y := by
  have one (n : α) : ‖∑ x ∈ W, c x*t n x‖^2 =
      ∑ x ∈ W, ∑ y ∈ W, (c x*conj (c y)*(t n x*conj (t n y))).re := by
    rw [← Complex.ofReal_re (‖∑ x ∈ W, c x*t n x‖^2),
      Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul_sum,Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul]
    congr 1
    ring
  simp_rw [one]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [gramEntry,mul_sum,Complex.re_sum]

lemma gram_split (W : Finset β) (g : β → γ) (A : β → β → ℝ) :
    (∑ x ∈ W, ∑ y ∈ W, A x y) =
      (∑ v ∈ W.image g, ∑ x ∈ W with g x = v, ∑ y ∈ W with g y = v, A x y) +
      ∑ x ∈ W, ∑ y ∈ W with g y ≠ g x, A x y := by
  have h (x : β) : (∑ y ∈ W, A x y) =
      (∑ y ∈ W with g y = g x, A x y) + ∑ y ∈ W with g y ≠ g x, A x y :=
    (sum_filter_add_sum_filter_not W (fun y => g y = g x) (A x)).symm
  simp_rw [h]
  rw [sum_add_distrib]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g:=g) (t:=W.image g)
    (fun x (hx : x ∈ W) => mem_image_of_mem g hx)]
  refine sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]

theorem block_sampling {I : Finset α} {W : Finset β} {t : α → β → ℂ} {g : β → γ}
    {P R : ℝ} (rp : 0 ≤ R)
    (diag : ∀ v ∈ W.image g, Sampling I t (W.filter fun x => g x = v) P)
    (off : ∀ x ∈ W, ∀ y ∈ W, g x ≠ g y →
      ‖∑ n ∈ I, t n x * conj (t n y)‖ ≤ R) :
    Sampling I t W (P+W.card*R) := by
  intro c
  rw [gram_identity,gram_split W g,add_mul]
  refine add_le_add ?_ ?_
  · rw [← sum_fiberwise_of_maps_to (g:=g) (t:=W.image g)
      (fun x (hx : x ∈ W) => mem_image_of_mem g hx) (fun x => ‖c x‖^2),mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [← gram_identity]
    exact diag v hv c
  calc
    _ ≤ ∑ x ∈ W, ∑ y ∈ W, ‖c x‖ * ‖c y‖ * R := by
      refine sum_le_sum fun x hx => ?_
      refine (sum_le_sum (g:=fun y => ‖c x‖ * ‖c y‖ * R) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
      intro y hy
      obtain ⟨m,d⟩ := mem_filter.mp hy
      unfold gramEntry
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (off x hx y m (Ne.symm d)) (by positivity)
    _ = (∑ x ∈ W, ‖c x‖)^2*R := by
      rw [sq,sum_mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => (sum_mul ..).symm
    _ ≤ _ := by
      have cs := sum_mul_sq_le_sq_mul_sq W (fun _ => (1:ℝ)) (fun x => ‖c x‖)
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
      exact (mul_le_mul_of_nonneg_right cs rp).trans_eq (by ring)

end
end GoldbachReview
