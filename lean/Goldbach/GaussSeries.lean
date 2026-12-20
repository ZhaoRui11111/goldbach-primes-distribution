import GaussNonunit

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

variable {w : ℝ → ℂ} {X η x ξ : ℝ}

def smoothMangoldt (w : ℝ → ℂ) (X x : ℝ) :=
  (∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
    (w (n/X) * e ((n:ℝ)*x))) / (X:ℂ)

def arcModel (q a : ℕ) [NeZero q] (w : ℝ → ℂ) (X ξ : ℝ) :=
  (∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
    (arcValue q a n * oscillatingTest w ξ (n/X))) / (X:ℂ)

def arcMode (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w) (X η ξ : ℝ) (j : ℤ) :=
  ∑ s ∈ arcSources q, arcFactor q a s *
    combinedMode s.2 (oscillatingTest_smooth hw ξ) X η standardCutoff j

theorem arcMode_sum (x : 0 < X) (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (q a : ℕ) [NeZero q] (ξ : ℝ) :
    HasSum (arcMode q a hw X η ξ) (arcModel q a w X ξ) := by
  have h := hasSum_sum (s:=arcSources q)
    (f:=fun s j => arcFactor q a s *
      combinedMode s.2 (oscillatingTest_smooth hw ξ) X η standardCutoff j)
    (a:=fun s => arcFactor q a s *
      ((∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
        (originValue s n * oscillatingTest w ξ (n/X))) / (X:ℂ)))
    (fun s _ => (oscillatingSeries hw v x s.2 ξ).mul_left _)
  have e : (∑ s ∈ arcSources q, arcFactor q a s *
      ((∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
        (originValue s n * oscillatingTest w ξ (n/X))) / (X:ℂ))) = arcModel q a w X ξ := by
    simp only [← mul_div_assoc,← sum_div,mul_sum,arcModel]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [arcValue,sum_mul,mul_sum]
    apply sum_congr rfl
    intro s _
    ring
  rw [e] at h
  exact h

omit [NeZero q] in
lemma gauss_phase_split (n : ℕ) (k : ℤ)
    (hx : x = (a:ℝ)/q + ξ/X + k) :
    e ((n:ℝ)*x) = e ((a:ℝ)*n/q) * e (ξ*(n/X)) := by
  have u : (n:ℝ)*x = (a:ℝ)*n/q + ξ*(n/X) + ((n:ℤ)*k:ℤ) := by
    rw [hx]
    push_cast
    ring
  rw [u,e_add_int,e_add]

lemma arcModel_error (ha : a.Coprime q) (xp : 0 < X)
    (hw : ∀ r, ‖w r‖ ≤ 1) (k : ℤ) (hx : x = (a:ℝ)/q + ξ/X + k) :
    ‖smoothMangoldt w X x - arcModel q a w X ξ‖ ≤
      ((Nat.log 2 ⌊3*X⌋₊:ℝ)*log q)*(1+√(q:ℝ))/X := by
  have b (n : ℕ) (_ : n ∈ Icc 1 ⌊3*X⌋₊) :
      ‖oscillatingTest w ξ (n/X)‖ ≤ 1 := by
    rw [oscillatingTest,norm_mul,norm_e,mul_one]
    exact hw _
  have h := gauss_nonunit_error ha ⌊3*X⌋₊ _ b
  have u (n : ℕ) : w (n/X) * e ((n:ℝ)*x) =
      e ((a:ℝ)*n/q) * oscillatingTest w ξ (n/X) := by
    rw [gauss_phase_split n k hx,oscillatingTest]
    ring
  rw [smoothMangoldt,arcModel,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp]
  simp only [u]
  exact div_le_div_of_nonneg_right h xp.le

lemma gauss_error_budget (xp : 1 ≤ X) (hq : (q:ℝ) ≤ √X) :
    ((Nat.log 2 ⌊3*X⌋₊:ℝ)*log q)*(1+√(q:ℝ))/X ≤
      8*(1+log X)^2 * X^(-3/4:ℝ) := by
  have p : 0 < X := by linarith
  have l := log_nonneg xp
  have qp : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have qx : (q:ℝ) ≤ X := hq.trans (by nlinarith [sq_sqrt p.le,sqrt_nonneg X])
  have a := (log_le_log qp qx).trans (by linarith : log X ≤ 1+log X)
  have b : 1 + √(q:ℝ) ≤ 2 * X^(1/4:ℝ) := by
    have h : √(√X) = X^(1/4:ℝ) := by
      rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul p.le]
      norm_num
    have u := (sqrt_le_sqrt hq).trans_eq h
    linarith [one_le_rpow xp (by norm_num : (0:ℝ) ≤ 1/4)]
  have h : X^(-3/4:ℝ) = X^(1/4:ℝ) / X := by
    rw [show (-3:ℝ)/4 = 1/4 - 1 by norm_num,rpow_sub p,rpow_one]
  rw [h]
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul (log2_bound xp) a (log_natCast_nonneg _) (by positivity))
    b (by positivity) (by positivity)) p.le).trans_eq ?_
  ring

/-- Unit and nonunit terms are separated on Λ itself, before the
    convolution expansion. Uniform in the offset and the window. -/
theorem gauss_expansion (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (h : ∀ r, ‖w r‖ ≤ 1) (xp : 1 ≤ X) (hq : (q:ℝ) ≤ √X) (ha : a.Coprime q)
    (k : ℤ) (hx : x = (a:ℝ)/q + ξ/X + k) :
    HasSum (arcMode q a hw X η ξ) (arcModel q a w X ξ) ∧
    ‖smoothMangoldt w X x - arcModel q a w X ξ‖ ≤ 8*(1+log X)^2 * X^(-3/4:ℝ) := by
  have p : 0 < X := by linarith
  exact ⟨arcMode_sum p hw v q a ξ,
    (arcModel_error ha p h k hx).trans (gauss_error_budget xp hq)⟩

end
end GoldbachReview
