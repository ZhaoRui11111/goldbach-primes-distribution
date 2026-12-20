import GaussSources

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

variable {X F B : ℝ}

/-- The input z and the coefficient b z are common to all denominators.
    Only primitive sources whose conductor divides q contribute. -/
def arcWindow (q a : ℕ) [NeZero q] (W : Finset SourcePoint)
    (b : SourcePoint → ℂ) (K : ℤ → ℝ → ℂ) (ξ : ℝ) :=
  ∑ z ∈ W with z.1.1 ∣ q, arcFactor q a z.1 * b z * K z.2 ξ

lemma arcWindow_filter (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) (B : ℝ) :
    ((fullWindow X F B).filter fun z => z.1.1 ∣ q) =
      arcSources q ×ˢ Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ) := by
  ext z
  rw [mem_filter,fullWindow,conductor_mem,mem_product,arcSources_mem,mem_Icc]
  constructor
  · rintro ⟨⟨_,p,h⟩,d⟩
    exact ⟨⟨d,p⟩,h⟩
  · rintro ⟨⟨d,p⟩,h⟩
    have u : q ≤ maxSource X F :=
      Nat.le_floor ((le_div_iff₀ (by linarith : 0 < F)).mpr big)
    exact ⟨⟨⟨Nat.pos_of_dvd_of_pos d (NeZero.pos q),
      (Nat.le_of_dvd (NeZero.pos q) d).trans u⟩,p,h⟩,d⟩

theorem arcWindow_eq (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) (a : ℕ)
    (b : SourcePoint → ℂ) (K : ℤ → ℝ → ℂ) (ξ : ℝ) :
    arcWindow q a (fullWindow X F B) b K ξ =
      ∑ s ∈ arcSources q, arcFactor q a s *
        ∑ j ∈ Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ), b (s,j) * K j ξ := by
  rw [arcWindow,arcWindow_filter fp big,sum_product]
  simp only [mul_sum,mul_assoc]

end
end GoldbachReview
