import TailClip
import TailPrime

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


lemma TailScale.cut_payment (h : TailScale X B) :
    24*X^9 + 16*X^2*(((circleCuts X).card:ℝ)+1) ≤ X^10 := by
  have xp := h.pos
  have c : ((circleCuts X).card:ℝ) ≤ 40*X^2 := by
    have e : 1+log X ≤ X := by linarith [log_le_sub_one_of_pos xp]
    refine (cut_count h.scale).trans ?_
    exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 40*X)).trans_eq (by ring)
  calc
    _ ≤ 24*X^9 + 16*X^2*(40*X^2+1) := by gcongr
    _ = 24*X^9 + 640*X^4 + 16*X^2 := by ring
    _ ≤ 24*X^9 + 640*X^9 + 16*X^9 := by gcongr <;> first | exact h.scale.le | norm_num
    _ = 680*X^9 := by ring
    _ ≤ X*X^9 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
    _ = _ := by ring

lemma tail_sup (xp : 0 < X) (G B σ x : ℝ) :
    0 ≤ circleR X G B σ x ∧ circleR X G B σ x ≤ 16*X^2 :=
  ⟨circleR_nonneg ..,(min_le_left _ _).trans
    ((pow_le_pow_left₀ (norm_nonneg _) (tail_prime xp x) 2).trans_eq (by ring))⟩

theorem TailScale.local_R (h : TailScale X B)
    (hp : 0 < primeWidth X G) (hu : primeWidth X G ≤ 1) (σ : ℝ)
    (hx : x ∈ shiftDomain) (hy : y ∈ shiftDomain)
    (xy : x ≤ y) (no : ∀ z ∈ Set.Icc x y, z ∉ circleCuts X) :
    |circleR X G B σ x - circleR X G B σ y| ≤ 24*X^9*(y-x) := by
  have v (z : ℝ) : 0 ≤ circleWrap (circleOther X G B σ) z :=
    circlePart_nonneg ..
  exact (tail_clip (norm_nonneg _) (norm_nonneg _) (v x) (v y)
    (tail_prime h.pos x) (tail_prime h.pos y) (h.prime_lip xy)
    (h.c0 hp hu σ hx hy xy no)).trans_eq (by ring)

theorem TailScale.far_R (h : TailScale X B)
    (hp : 0 < primeWidth X G) (hu : primeWidth X G ≤ 1) (σ : ℝ) :
    FarDecay X (circleR X G B σ) := by
  have xp := h.pos
  exact tail_decay (L:=24*X^9) (M:=16*X^2) (circleCuts X) (by positivity) (by positivity)
    (circleR_periodic X G B σ) (circleR_measurable X G B σ) (tail_sup xp G B σ)
    (fun _ hx _ hy xy no => h.local_R hp hu σ hx hy xy no) h.cut_payment

end
end GoldbachReview
