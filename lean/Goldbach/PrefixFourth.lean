import PoissonGrid


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

variable {α β : Type*}

/-- Two finite Cauchy inequalities give the fourth-moment loss. -/
lemma fourth_sum (s : Finset α) (v : α → ℂ) :
    ‖∑ i ∈ s, v i‖^4 ≤ (s.card:ℝ)^3 * ∑ i ∈ s, ‖v i‖^4 := by
  have sqsum (f : α → ℝ) : (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ)*∑ i ∈ s, f i^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  calc
    _ ≤ (∑ i ∈ s, ‖v i‖)^4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _
    _ = ((∑ i ∈ s, ‖v i‖)^2)^2 := by ring
    _ ≤ ((s.card:ℝ)*∑ i ∈ s, ‖v i‖^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (sqsum _) _
    _ ≤ _ := by
      rw [mul_pow]
      have t := sqsum (fun i => ‖v i‖^2)
      simp only [← pow_mul] at t
      exact (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans_eq (by norm_num; ring)

lemma fourth_sub (a b : ℂ) : ‖a-b‖^4 ≤ 8*(‖a‖^4+‖b‖^4) := by
  have t := fourth_sum (univ : Finset Bool) (fun x => if x then a else -b)
  simp [sub_eq_add_neg] at t ⊢
  norm_num at t
  exact t

lemma fourth_grid (s : Finset α) (w : Finset β) (v : α → β → ℂ) {P : ℝ}
    (u : ∀ i ∈ s, ∑ z ∈ w, ‖v i z‖^4 ≤ P) :
    (∑ z ∈ w, ‖∑ i ∈ s, v i z‖^4) ≤ (s.card:ℝ)^4 * P := by
  refine (sum_le_sum fun z _ => fourth_sum s (fun i => v i z)).trans ?_
  rw [← mul_sum, sum_comm]
  have h := sum_le_sum u
  rw [sum_const, nsmul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (s.card:ℝ)^3)).trans_eq (by ring)

lemma fourth_product (w : Finset β) (v u : β → ℂ) {D P : ℝ}
    (hv : ∀ z ∈ w, ‖v z‖ ≤ D) (hu : (∑ z ∈ w, ‖u z‖^4) ≤ P) :
    (∑ z ∈ w, ‖v z*u z‖^4) ≤ D^4*P := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ D^4))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv z hz) _) (by positivity)

variable {q J R : ℕ} [NeZero q] {W : Finset (Sample q)}

def prefixSum (q R t : ℕ) (z : Sample q) :=
  ∑ i ∈ range t, conj (phase q (R+i) z)

def prefixCost (q J R : ℕ) : ℝ :=
  128*(1+log (4*(R:ℝ)^2))^3*R^2*((q:ℝ)*J+4*(R:ℝ)^2)

theorem prefixFourth (hR : 1 ≤ R) (hj : 1 ≤ J) (hw : Heights W J) {t : ℕ} (ht : t ≤ R) :
    (∑ z ∈ W, ‖prefixSum q R t z‖^4) ≤ prefixCost q J R := by
  let p : Poly := ⟨Ico R (R+t),fun _ => 1⟩
  have rp : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have a : Shape q 1 R (p.unitsOnly q) := by
    apply Shape.dyadic (by linarith)
    intro n hn
    obtain ⟨u,d⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ : R ≤ n ∧ n < R+t := mem_Ico.mp u
    refine ⟨?_,?_,d⟩
    · have y : (R:ℝ) ≤ n := by exact_mod_cast lo
      linarith
    · exact_mod_cast (show n ≤ 2*R by omega)
  have eq (z : Sample q) : prefixSum q R t z = conj ((p.unitsOnly q).eval z) := by
    rw [Poly.eval_unitsOnly,prefixSum,Poly.eval]
    simp only [p,one_mul,map_sum,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  have v := shortFourth a rp (show (0:ℝ) ≤ 1 by norm_num)
    (fun _ _ => by simp [Poly.unitsOnly,p]) hj hw
  simp only [eq,Complex.norm_conj,prefixCost]
  simpa only [one_pow,mul_one] using v

end
end GoldbachReview
