import ArcFourthLow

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


structure ArcTwo (a : ℝ → ℂ) (A : ℝ) where
  d : ℝ → ℂ
  w : Weight a d
  b : ℝ → ℂ
  w₁ : Weight d b
  bounds : ∀ x ∈ compactRange, ‖a x‖ ≤ A ∧ ‖d x‖ ≤ A ∧ ‖b x‖ ≤ A

def ArcTwo.mul (p : ArcTwo a A) (r : ArcTwo b B) : ArcTwo (fun t => a t * b t) (4*A*B) := by
  have t := p.w.arcMul r.w
  have u := (p.w₁.arcMul r.w).arcAdd (p.w.arcMul r.w₁)
  refine ⟨_,t,_,u,?_⟩
  intro x hx
  obtain ⟨a₀,a₁,a₂⟩ := p.bounds x hx
  obtain ⟨b₀,b₁,b₂⟩ := r.bounds x hx
  have m := mul_nonneg ((norm_nonneg _).trans a₀) ((norm_nonneg _).trans b₀)
  exact ⟨(arc_mul_bound a₀ b₀).trans (by linarith only [m]),
    (arc_add_bound (arc_mul_bound a₁ b₀) (arc_mul_bound a₀ b₁)).trans (by linarith only [m]),
    (arc_add_bound (arc_add_bound (arc_mul_bound a₂ b₀) (arc_mul_bound a₁ b₁))
      (arc_add_bound (arc_mul_bound a₁ b₁) (arc_mul_bound a₀ b₂))).trans_eq (by ring)⟩

/-- |h| ≥ L and upper bounds on h' and h'' imply C² control of 1/h. -/
def arc_inverse (p : Weight a da) (r : Weight da b)
    (lp : 0 < L) (low : ∀ x ∈ compactRange, L ≤ ‖a x‖)
    (high : ∀ x ∈ compactRange, ‖da x‖ ≤ 8192*L ∧ ‖b x‖ ≤ 8192*L) :
    ArcTwo a⁻¹ (2^30/L) := by
  let d := fun x => (-da x) * (a⁻¹ x * a⁻¹ x)
  have nz (x) (hx : x ∈ compactRange) : a x ≠ 0 :=
    norm_pos_iff.mp (lp.trans_le (low x hx))
  have w : Weight a⁻¹ d := by
    constructor
    · intro x hx
      simpa only [d,Pi.inv_apply,div_eq_mul_inv,sq,mul_inv] using (p.slope x hx).inv (nz x hx)
    · have t : ContinuousOn a⁻¹ compactRange := p.continuous.inv₀ nz
      exact p.cont.neg.mul (t.mul t)
  have neg : Weight (-da) (-b) := ⟨fun x hx => (r.slope x hx).neg,r.cont.neg⟩
  have w₁ := neg.arcMul (w.arcMul w)
  refine ⟨d,w,_,w₁,?_⟩
  intro x hx
  obtain ⟨m,n⟩ := high x hx
  have inv : ‖a⁻¹ x‖ ≤ 1/L := by
    rw [Pi.inv_apply,norm_inv,← one_div]
    exact one_div_le_one_div_of_le lp (low x hx)
  have md : ‖-da x‖ ≤ 8192*L := (norm_neg _).trans_le m
  have nb : ‖-b x‖ ≤ 8192*L := (norm_neg _).trans_le n
  have z := arc_mul_bound inv inv
  have d₁ : ‖d x‖ ≤ 8192/L :=
    (arc_mul_bound md z).trans_eq (by field_simp)
  refine ⟨inv.trans (div_le_div_of_nonneg_right (by norm_num) lp.le),
    d₁.trans (div_le_div_of_nonneg_right (by norm_num) lp.le),?_⟩
  have k := (norm_add_le ..).trans
    (add_le_add (arc_mul_bound nb z)
      (arc_mul_bound md ((norm_add_le ..).trans
        (add_le_add (arc_mul_bound d₁ inv) (arc_mul_bound inv d₁)))))
  refine k.trans ?_
  field_simp
  norm_num

end
end GoldbachReview
