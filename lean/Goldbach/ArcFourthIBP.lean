import ArcFourthInverse

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open LixiangAnalyticNumberTheory.SieveMethods
open Real
variable {a b da db h v : ℝ → ℂ} {A B L : ℝ}


def arcOsc (a v : ℝ → ℂ) := ∫ t in (1/2:ℝ)..4, a t * v t

lemma arc_ibp (p : Weight a da) (z : Vanish a)
    (w : Weight v (fun x => v x * h x)) :
    arcOsc da v = -arcOsc (fun x => a x * h x) v := by
  have t := intervalIntegral.integral_deriv_mul_eq_sub (u:=a) (u':=da) (v:=v)
    (v':=fun x => v x * h x) (a:=(1/2:ℝ)) (b:=4)
    (by rw [compact_eq]; exact p.slope) (by rw [compact_eq]; exact w.slope)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) p.cont)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) w.cont)
  rw [z.left,z.right,zero_mul,zero_mul,sub_zero] at t
  rw [eq_neg_iff_add_eq_zero,arcOsc,arcOsc,← intervalIntegral.integral_add]
  · refine Eq.trans ?_ t
    exact intervalIntegral.integral_congr fun x _ => by ring
  · exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (p.cont.mul w.continuous)
  · simp_rw [mul_right_comm (a _) _ (v _),mul_assoc]
    exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (p.continuous.mul w.cont)

lemma arc_transfer (p : Weight a da) (z : Vanish a)
    (w : Weight v (fun x => v x * h x)) (inv : Weight h⁻¹ db)
    (nz : ∀ x ∈ compactRange, h x ≠ 0) :
    arcOsc a v = -arcOsc (fun x => da x * h⁻¹ x + a x * db x) v := by
  have vz : Vanish (fun x => a x * h⁻¹ x) :=
    ⟨by simp only [z.left,zero_mul],by simp only [z.right,zero_mul]⟩
  rw [arc_ibp (p.arcMul inv) vz w,neg_neg]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [compact_eq] at hx
  simp only [Pi.inv_apply,mul_assoc,inv_mul_cancel_left₀ (nz _ hx)]

lemma arc_plain (pa : 0 ≤ A) (p : ∀ x ∈ compactRange, ‖a x‖ ≤ A) (u : ∀ x, ‖v x‖ = 1) :
    ‖arcOsc a v‖ ≤ 4*A := by
  have r := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/2:ℝ)) (b:=4)
    (f:=fun x => a x * v x) (C:=A) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at hx
      rw [norm_mul,u,mul_one]
      exact p x ⟨hx.1.le,hx.2⟩)
  exact r.trans (by norm_num; linarith)

theorem arc_twice (p : ArcTwo a A) (z : Vanish a) (z₁ : Vanish p.d)
    (w : Weight v (fun x => v x * h x)) (unit : ∀ x, ‖v x‖ = 1)
    (inv : ArcTwo h⁻¹ B) (nz : ∀ x ∈ compactRange, h x ≠ 0) :
    ‖arcOsc a v‖ ≤ 32*A*B^2 := by
  let r := p.mul inv
  have v₁ : Vanish r.d := by
    change Vanish (fun x => p.d x * h⁻¹ x + a x * inv.d x)
    exact ⟨by simp only [z.left,z₁.left,zero_mul,zero_add],
      by simp only [z.right,z₁.right,zero_mul,zero_add]⟩
  have e : arcOsc a v = -arcOsc r.d v := arc_transfer p.w z w inv.w nz
  rw [e,arc_transfer r.w₁ v₁ w inv.w nz,neg_neg]
  have aa := (norm_nonneg _).trans (p.bounds 4 (by constructor <;> norm_num)).1
  have bb := (norm_nonneg _).trans (inv.bounds 4 (by constructor <;> norm_num)).1
  refine (arc_plain (A:=2*(4*A*B*B)) (by positivity) ?_ unit).trans_eq (by ring)
  intro x hx
  exact arc_add_bound (arc_mul_bound (r.bounds x hx).2.2 (inv.bounds x hx).1)
    (arc_mul_bound (r.bounds x hx).2.1 (inv.bounds x hx).2.1)

end
end GoldbachReview
