import FejerCount

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

lemma fejer_near_sum {r : ℕ} {H : ℝ} (qp : 0 < q) (hp : 0 ≤ H)
    (S : Finset ℕ) (m : ∀ n ∈ S, n ≡ r [MOD q]) (a : ℝ) :
    (∑ n ∈ S, fejerNear H a n) ≤ (2*H)/q+1 := by
  let W := S.filter fun n : ℕ => (n:ℝ) ∈ Set.Icc (a-H) (a+H)
  have b := fejer_interval_count (r:=r) (a:=a-H) (b:=a+H) qp (by linarith) W
    (fun n hn => m n (mem_filter.mp hn).1) (fun _ hn => (mem_filter.mp hn).2)
  rw [show a+H-(a-H) = 2*H by ring] at b
  refine le_trans (le_of_eq ?_) b
  unfold fejerNear W
  simp only [Set.indicator]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem fejer_discrete (xp : 0 < X) (rp : 1 ≤ R) (nx : (N:ℝ) ≤ 2*X)
    (ap : 0 ≤ a) (bu : b ≤ 2*X) (l : Set.Ioo a b ⊆ I) (u : I ⊆ Set.Icc a b)
    (q r : ℕ) (qp : 0 < q) :
    (∑ n ∈ Icc 1 N with n ≡ r [MOD q],
      ‖FejerPoly X R (fejerCoeff X R a b) n - I.indicator (fun _ => (1:ℂ)) (n:ℝ)‖) ≤
      100*(X / q / √(R:ℝ) + 1) := by
  let S := (Icc 1 N).filter fun n => n ≡ r [MOD q]
  let H := 4*X/√(R:ℝ)
  have h : 0 ≤ H := by unfold H; positivity
  have t (n : ℕ) (hn : n ∈ S) : (n:ℝ) ∈ Set.Icc 0 (2*X) :=
    ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2).trans nx⟩
  have m (n : ℕ) (hn : n ∈ S) : n ≡ r [MOD q] := (mem_filter.mp hn).2
  have k := fejer_interval_count qp (by linarith) S m t
  rw [sub_zero] at k
  refine (sum_le_sum (s:=S) fun n hn => fejer_point xp rp ap bu l u (t n hn)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  refine (add_le_add (add_le_add (fejer_near_sum qp h S m a) (fejer_near_sum qp h S m b))
    (mul_le_mul_of_nonneg_right k (by positivity))).trans ?_
  have sr : 1 ≤ √(R:ℝ) := one_le_sqrt.mpr (by exact_mod_cast rp)
  have p : 2/√(R:ℝ) ≤ 2 := div_le_self (by norm_num) sr
  unfold H
  have t₁ : 0 ≤ X / q / √(R:ℝ) := by positivity
  rw [show 2*(4*X/√(R:ℝ))/q = 8*(X/q/√(R:ℝ)) by ring,
      show (2*X/q+1)*(2/√(R:ℝ)) = 4*(X/q/√(R:ℝ)) + 2/√(R:ℝ) by ring]
  linarith only [p,t₁]

end
end GoldbachReview
