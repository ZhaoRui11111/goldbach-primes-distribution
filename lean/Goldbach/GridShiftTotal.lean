import GridShiftPoint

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



variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

variable {σ : ℝ} {M f : ℕ}

theorem grid_shift_total (xp : 1 ≤ X) (tp : 0 < T) (Qp : 0 < Q) (Qb : Q^2 ≤ X)
    (mb : (M:ℝ) ≤ X) (fp : 0 < f) (sg : σ = 1 ∨ σ = -1)
    (S : ℕ → Finset (ℕ × ℕ)) (v : ℕ → ℕ × ℕ → ℝ)
    (h : ∀ q ∈ Icc 1 M, f ∣ q → ∀ p ∈ S q,
      0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      x ∈ minorAway p.1 T (T/(2*X)) ∧ ∃ a : ℤ, v q p = (a:ℝ)/q - σ*((p.2:ℝ)/p.1)) :
    (∑ q ∈ Icc 1 M with f ∣ q, (f:ℝ)/q *
      ∑ p ∈ S q, (tau p.1)⁻¹ * ((q:ℝ)*(1+X*|x-v q p|))⁻¹) ≤
        (1+log X)*gridCost X T Q := by
  have cp : 0 ≤ gridCost X T Q := by
    have z := zero_lt_one.trans_le xp
    unfold gridCost
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (reciprocal_multiples xp mb fp) cp)
  rw [sum_mul]
  refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨t,b⟩ := mem_filter.mp hq
  obtain ⟨l,r⟩ := mem_Icc.mp t
  exact grid_shift_point xp tp Qp Qb l ((Nat.cast_le.mpr r).trans mb) sg (S q) (v q) (h q t b)

end
end GoldbachReview
