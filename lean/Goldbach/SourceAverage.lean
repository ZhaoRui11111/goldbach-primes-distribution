import ConductorMultiples

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open MeasureTheory

open Filter

variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}

def srcLoss (q : ℕ) (J : ℕ) (b : SourcePoint → ℂ) :=
  ∑ s ∈ arcSources q, (s.1:ℝ)/q.totient * ∑ j ∈ Icc (-(J:ℤ)) (J:ℤ), ‖b (s,j)‖^2

lemma srcLoss_eq (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) (B : ℝ)
    (b : SourcePoint → ℂ) :
    srcLoss q (windowHeight X F B) b =
    ∑ z ∈ fullWindow X F B with z.1.1 ∣ q, (z.1.1:ℝ)/q.totient * ‖b z‖^2 := by
  rw [arcWindow_filter fp big B,sum_product,srcLoss]
  simp only [mul_sum]

theorem source_average (x : 1 < X) (fp : 1 ≤ F) (B : ℝ) (b : SourcePoint → ℂ) :
    (∑ q ∈ Icc 1 (maxSource X F), srcLoss q (windowHeight X F B) b) ≤
      6*(1+log X)^2 * ∑ z ∈ fullWindow X F B, ‖b z‖^2 := by
  let Q := maxSource X F
  have pq : (Q:ℝ) ≤ X :=
    (le_mul_of_one_le_right (Nat.cast_nonneg Q) fp).trans
      ((from_window x fp le_rfl).trans (rpow_le_self_of_one_le x.le (by norm_num)))
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ z ∈ fullWindow X F B with z.1.1 ∣ q,
        (z.1.1:ℝ)/q.totient * ‖b z‖^2 := by
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨l,u⟩ := mem_Icc.mp hq
      let inst : NeZero q := ⟨Nat.ne_of_gt l⟩
      exact srcLoss_eq fp (from_window x fp u) B b
    _ ≤ _ := by
      simp only [sum_filter]
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun z hz => ?_
      have h := totient_multiples x.le pq (conductor_mem.mp hz).1.1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
      rw [sum_filter,sum_mul]
      simp only [ite_mul,zero_mul,le_refl]

end
end GoldbachReview
