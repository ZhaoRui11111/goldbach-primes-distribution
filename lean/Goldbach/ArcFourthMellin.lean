import ArcFourthLeibniz

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open LixiangAnalyticNumberTheory.DirichletLFunctions
variable {f q : ℕ} {W : Finset (Sample f)} {K : ℤ → ℝ → ℂ}
  {c : Sample f → ℂ} {μ : Measure ℝ} {D H : ℝ}


open Real LixiangAnalyticNumberTheory.SieveMethods

def arcRemod (P : ℤ → ℝ → ℂ) (j : ℤ) (t : ℝ) := P j t * tone j 0 t

lemma arc_pair_phase (P : ℤ → ℝ → ℂ) (x : ArcPairIndex f) (t : ℝ) :
    arcKPair (arcRemod P) x t = arcKPair P x t * tone (arcPair x).2 0 t := by
  simp only [arcKPair,arcRemod,arcPair,Prod.snd_add,tone_eq,zero_mul,sub_zero,Int.cast_add,
    mul_add,e_add]
  ring

lemma arc_cross_phase (P : ℤ → ℝ → ℂ) (x y : ArcPairIndex f) (t : ℝ) :
    arcCross (arcRemod P) x y t = arcCross P x y t * tone (arcDelta x y) 0 t := by
  simp only [arcCross,arc_pair_phase,tone_eq,arcDelta,Int.cast_sub,zero_mul,sub_zero,mul_sub,map_mul]
  rw [sub_eq_add_neg,e_add,e_neg,Complex.star_def]
  ring

def arcMeasure : Measure ℝ := volume.restrict (Set.Ioc (1/2:ℝ) 4)

lemma arc_cross_integral (P : ℤ → ℝ → ℂ) (x y : ArcPairIndex f) :
    (∫ t, arcCross (arcRemod P) x y t ∂arcMeasure) =
      oscIntegral (arcCross P x y) (arcDelta x y) 0 := by
  simp only [arcMeasure,arc_cross_phase,oscIntegral,intervalIntegral.integral_of_le
    (by norm_num : (1/2:ℝ) ≤ 4)]

def arcMellinCost (D : ℝ) := 262144 * (8*(8*D*D)*(8*D*D))

theorem arc_mellin {P : ℤ → ℝ → ℂ}
    (p : ∀ z ∈ W, Smooth3 (P z.2) D) :
    ArcKernel W (arcRemod P) arcMeasure (arcMellinCost D) := by
  have pair (x : ArcPairIndex f) (hx : x ∈ W ×ˢ W) :
      Nonempty (Smooth3 (arcKPair P x) (8*D*D)) :=
    ⟨(p x.1 (mem_product.mp hx).1).arcMul (p x.2 (mem_product.mp hx).2)⟩
  have cross (x : ArcPairIndex f) (hx : x ∈ W ×ˢ W)
      (y : ArcPairIndex f) (hy : y ∈ W ×ˢ W) :
      Nonempty (Smooth3 (arcCross P x y) (8*(8*D*D)*(8*D*D))) :=
    ⟨(pair x hx).some.arcMul (pair y hy).some.arcStar⟩
  refine ⟨?_,?_,?_⟩
  · unfold arcMellinCost
    rw [mul_assoc 8,← sq]
    positivity
  · intro x hx y hy
    have c := (cross x hx y hy).some
    have t := (c.w.integrable (arcDelta x y) 0).1
    change Integrable (fun a => arcCross (arcRemod P) x y a) arcMeasure
    simp_rw [arc_cross_phase]
    exact t
  · intro x hx y hy
    rw [arc_cross_integral,mul_one_div]
    exact (cross x hx y hy).some.zero_decay _

end
end GoldbachReview
