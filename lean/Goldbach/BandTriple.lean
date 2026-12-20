import BandMoments

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.ExponentialSums (vanDerCorput_integral_second_deriv)
variable {η X W F α r D B : ℝ} {j : ℤ} {w a d : ℝ → ℂ}

structure BandTriple (a : ℝ → ℂ) (D : ℝ) where
  d : ℝ → ℂ
  b : ℝ → ℂ
  c : ℝ → ℂ
  w : Weight a d
  w₁ : Weight d b
  w₂ : Weight b c
  bounds : ∀ x ∈ compactRange, ‖a x‖ ≤ D ∧ ‖d x‖ ≤ D ∧ ‖b x‖ ≤ D ∧ ‖c x‖ ≤ D

lemma band_one_mul {a b : ℂ} (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ D) : ‖a*b‖ ≤ D :=
  (arc_mul_bound u v).trans_eq (one_mul _)

lemma band_triple {M : ℕ → ℝ → ℂ}
    (p : ∀ {n : ℕ}, n ≤ 2 → Weight (M n) (fun t => bandSpeed t * M (n+1) t))
    (b : ∀ {n : ℕ}, n ≤ 3 → ∀ t ∈ compactRange, ‖M n t‖ ≤ D) :
    Nonempty (BandTriple (M 0) (8*D)) := by
  obtain ⟨_,_,v,w,r⟩ := band_speed_facts
  have t₀ := p (n:=0) (by decide)
  have t₁ := p (n:=1) (by decide)
  have t₂ := p (n:=2) (by decide)
  have h₁ := v.arcMul t₁
  have h₂ := (w.arcMul t₁).arcAdd (v.arcMul (v.arcMul t₂))
  refine ⟨⟨_,_,_,t₀,h₁,h₂,?_⟩⟩
  intro t ht
  obtain ⟨x,y,z⟩ := r t ht
  have b₀ := b (n:=0) (by decide) t ht
  have b₁ := b (n:=1) (by decide) t ht
  have b₂ := b (n:=2) (by decide) t ht
  have b₃ := b (n:=3) (by decide) t ht
  have dp := (norm_nonneg _).trans b₀
  refine ⟨b₀.trans (by linarith only [dp]),(band_one_mul x b₁).trans (by linarith only [dp]),
    (arc_add_bound (band_one_mul y b₁) (band_one_mul x (band_one_mul x b₂))).trans
      (by linarith only [dp]),?_⟩
  have a := arc_add_bound (band_one_mul z b₁) (band_one_mul y (band_one_mul x b₂))
  have c := band_one_mul x (arc_add_bound (band_one_mul y b₂) (band_one_mul x (band_one_mul x b₃)))
  have e := arc_add_bound ((band_one_mul y (band_one_mul x b₂)).trans
    (by linarith only [dp] : D ≤ 2*D)) c
  exact (norm_add_le ..).trans ((add_le_add a e).trans (by linarith only [dp]))

variable {u v : ℝ → ℂ} {A : ℝ}

def Smooth3.bandMul (p : Smooth3 u A) (r : BandTriple v B) :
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
