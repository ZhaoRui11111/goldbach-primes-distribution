import TailFold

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


lemma TailScale.c0 (h : TailScale X B) (hp : 0 < primeWidth X G) (hu : primeWidth X G ≤ 1)
    (σ : ℝ) (hx : x ∈ shiftDomain) (hy : y ∈ shiftDomain)
    (xy : x ≤ y) (no : ∀ z ∈ Set.Icc x y, z ∉ circleCuts X) :
    |circleWrap (circleOther X G B σ) x - circleWrap (circleOther X G B σ) y| ≤
      3*X^8*(y-x) := by
  have a : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have b : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  obtain ⟨⟨q,n⟩,m,i,hi,t⟩ := tile_cover h.scale.le a
  have qp : 1 ≤ q := (arcList_iff.mp m).1.1
  let inst : NeZero q := ⟨by omega⟩
  have u := (tile_stable h.scale m hi xy no).mp t
  rw [circleWrap,circleWrap,periodPoint_self hx,periodPoint_self hy,circleOther,
    circlePart_on _ h.scale a m t,circlePart_on _ h.scale b m u]
  refine (abs_norm_sub_norm_le ..).trans ((h.other (F:=2^i) (one_le_pow₀ (by norm_num))
    hp hu q n σ _ _).trans_eq ?_)
  rw [show arcOffsetX X (q,n) x - arcOffsetX X (q,n) y = X*(x-y) by
    unfold arcOffsetX; ring,abs_mul,abs_of_pos h.pos,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr xy)]
  ring

lemma tail_clip {a b c d : ℝ} (aa : 0 ≤ a) (bb : 0 ≤ b) (cc : 0 ≤ c) (dd : 0 ≤ d)
    (am : a ≤ M) (bm : b ≤ M) (f : |a-b| ≤ L) (g : |c-d| ≤ L) :
    |min (a^2) (c^2) - min (b^2) (d^2)| ≤ 2*M*L := by
  have sq (u v : ℝ) (up : 0 ≤ u) (vp : 0 ≤ v) :
      min (u^2) (v^2) = (min u v)^2 := by
    rcases le_total u v with i|i
    · rw [min_eq_left i,min_eq_left (pow_le_pow_left₀ up i 2)]
    · rw [min_eq_right i,min_eq_right (pow_le_pow_left₀ vp i 2)]
  have e : |min a c - min b d| ≤ L := by
    rw [abs_sub_le_iff]
    have f' := abs_sub_le_iff.mp f
    have g' := abs_sub_le_iff.mp g
    constructor
    · rw [sub_le_iff_le_add,add_min]
      exact le_min ((min_le_left _ _).trans (sub_le_iff_le_add.mp f'.1))
        ((min_le_right _ _).trans (sub_le_iff_le_add.mp g'.1))
    · rw [sub_le_iff_le_add,add_min]
      exact le_min ((min_le_left _ _).trans (sub_le_iff_le_add.mp f'.2))
        ((min_le_right _ _).trans (sub_le_iff_le_add.mp g'.2))
  have z := add_nonneg (le_min aa cc) (le_min bb dd)
  rw [sq _ _ aa cc,sq _ _ bb dd,sq_sub_sq,abs_mul,abs_of_nonneg z]
  have bnd : min a c + min b d ≤ 2*M := by
    rw [two_mul]
    exact add_le_add ((min_le_left _ _).trans am) ((min_le_left _ _).trans bm)
  exact mul_le_mul bnd e (abs_nonneg _) (by linarith)

end
end GoldbachReview
