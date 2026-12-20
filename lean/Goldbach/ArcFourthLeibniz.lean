import ArcFourthTotals

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

variable {u v du dv : ℝ → ℂ} {A B : ℝ}

lemma Weight.arcStar (p : Weight u du) : Weight (fun t => conj (u t)) (fun t => conj (du t)) :=
  ⟨fun t ht => (p.slope t ht).star,p.cont.star⟩

def Smooth3.arcStar (p : Smooth3 u A) : Smooth3 (fun t => conj (u t)) A where
  d t := conj (p.d t)
  b t := conj (p.b t)
  c t := conj (p.c t)
  w := p.w.arcStar
  w₁ := p.w₁.arcStar
  w₂ := p.w₂.arcStar
  z := ⟨by simp only [p.z.left,map_zero],by simp [p.z.right]⟩
  z₁ := ⟨by simp only [p.z₁.left,map_zero],by simp [p.z₁.right]⟩
  bounds t ht := by simp only [Complex.norm_conj]; exact p.bounds _ ht

lemma Weight.arcAdd (p : Weight u du) (r : Weight v dv) :
    Weight (fun t => u t + v t) (fun t => du t + dv t) :=
  ⟨fun t ht => (p.slope t ht).add (r.slope t ht),p.cont.add r.cont⟩

lemma Weight.arcMul (p : Weight u du) (r : Weight v dv) :
    Weight (fun t => u t * v t) (fun t => du t * v t + u t * dv t) :=
  ⟨fun t ht => (p.slope t ht).mul (r.slope t ht),
    (p.cont.mul r.continuous).add (p.continuous.mul r.cont)⟩

lemma arc_mul_bound {a b : ℂ} (h : ‖a‖ ≤ A) (g : ‖b‖ ≤ B) : ‖a*b‖ ≤ A*B :=
  (norm_mul _ _).trans_le (mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans h))

lemma arc_add_bound {a b : ℂ} (h : ‖a‖ ≤ A) (g : ‖b‖ ≤ A) : ‖a+b‖ ≤ 2*A :=
  (norm_add_le _ _).trans ((add_le_add h g).trans_eq (two_mul _).symm)

/-- A third derivative is admitted here in exchange for the existing Mellin
    estimate. The numerical factor 8 is the largest Leibniz row sum. -/
def Smooth3.arcMul (p : Smooth3 u A) (r : Smooth3 v B) :
    Smooth3 (fun t => u t * v t) (8*A*B) := by
  have w := p.w.arcMul r.w
  have w₁ := (p.w₁.arcMul r.w).arcAdd (p.w.arcMul r.w₁)
  have w₂ := ((p.w₂.arcMul r.w).arcAdd (p.w₁.arcMul r.w₁)).arcAdd
    ((p.w₁.arcMul r.w₁).arcAdd (p.w.arcMul r.w₂))
  refine ⟨_,_,_,w,w₁,w₂,⟨by simp only [p.z.left,zero_mul],by simp [p.z.right]⟩,
    ⟨by simp only [p.z₁.left,p.z.left,zero_mul,zero_add],by simp [p.z₁.right,p.z.right]⟩,?_⟩
  intro t ht
  obtain ⟨a₀,a₁,a₂,a₃⟩ := p.bounds t ht
  obtain ⟨b₀,b₁,b₂,b₃⟩ := r.bounds t ht
  have m := mul_nonneg ((norm_nonneg _).trans a₀) ((norm_nonneg _).trans b₀)
  exact ⟨(arc_mul_bound a₀ b₀).trans (by linarith only [m]),
    (arc_add_bound (arc_mul_bound a₁ b₀) (arc_mul_bound a₀ b₁)).trans (by linarith only [m]),
    (arc_add_bound (arc_add_bound (arc_mul_bound a₂ b₀) (arc_mul_bound a₁ b₁))
      (arc_add_bound (arc_mul_bound a₁ b₁) (arc_mul_bound a₀ b₂))).trans (by linarith only [m]),
    (arc_add_bound
      (arc_add_bound (arc_add_bound (arc_mul_bound a₃ b₀) (arc_mul_bound a₂ b₁))
        (arc_add_bound (arc_mul_bound a₂ b₁) (arc_mul_bound a₁ b₂)))
      (arc_add_bound (arc_add_bound (arc_mul_bound a₂ b₁) (arc_mul_bound a₁ b₂))
        (arc_add_bound (arc_mul_bound a₁ b₂) (arc_mul_bound a₀ b₃)))).trans_eq (by ring)⟩

end
end GoldbachReview
