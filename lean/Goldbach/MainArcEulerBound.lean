import MainArcModel

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {p m n q l N : ℕ}


/-- Positive multiplicative weights carried by squarefree integers. -/
def mainArcSq (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n then ∏ p ∈ n.primeFactors, w p else 0, by simp⟩

lemma mainArcSq_apply (w : ℕ → ℝ) (n : ℕ) :
    mainArcSq w n = if Squarefree n then ∏ p ∈ n.primeFactors, w p else 0 := rfl

lemma mainArcSq_mult (w : ℕ → ℝ) : (mainArcSq w).IsMultiplicative := by
  refine ⟨by simp [mainArcSq_apply], ?_⟩
  intro a b hc
  simp only [mainArcSq_apply,Nat.squarefree_mul hc,hc.primeFactors_mul,
    prod_union hc.disjoint_primeFactors]
  split_ifs <;> first | solve | simp | tauto

lemma mainArcSq_prime (w : ℕ → ℝ) (hp : p.Prime) : mainArcSq w p = w p := by
  simp [mainArcSq_apply, hp.primeFactors,hp.prime.squarefree]

lemma mainArcSq_nonneg {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (n : ℕ) :
    0 ≤ mainArcSq w n := by
  rw [mainArcSq_apply]
  split
  · exact prod_nonneg fun p _ => hw p
  · exact le_rfl

lemma mainArcSq_product (w : ℕ → ℝ) {u : Finset ℕ} (hu : ∀ p ∈ u, p.Prime) :
    (∑ d ∈ (∏ p ∈ u, p).divisors, mainArcSq w d) =
    ∏ p ∈ u, (1 + w p) := by
  have hs := Nat.squarefree_prod_primeFactors (∏ p ∈ u, p)
  rw [Nat.primeFactors_prod hu] at hs
  rw [← (mainArcSq_mult w).prodPrimeFactors_one_add_of_squarefree hs,Nat.primeFactors_prod hu]
  exact prod_congr rfl fun p hp => by rw [mainArcSq_prime w (hu p hp)]

lemma mainArcSq_bound {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (k : ℕ) :
    (∑ n ∈ range k, mainArcSq w n) ≤
      ∏ p ∈ (range k).filter Nat.Prime, (1+w p) := by
  let u := (range k).filter Nat.Prime
  have hu : ∀ p ∈ u, p.Prime := fun _ h => (mem_filter.mp h).2
  rw [← mainArcSq_product w hu, ← sum_filter_of_ne (p:=Squarefree)
    (by intro n _ h; by_contra hn; simp [mainArcSq_apply,hn] at h)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => mainArcSq_nonneg hw n)
  intro n hn
  obtain ⟨hk,hs⟩ := mem_filter.mp hn
  apply Nat.mem_divisors.mpr
  refine ⟨?_, (prod_pos fun p h => (hu p h).pos).ne'⟩
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
  apply prod_dvd_prod_of_subset
  intro p hp
  exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero)
    (Nat.dvd_of_mem_primeFactors hp)).trans_lt (mem_range.mp hk)), Nat.prime_of_mem_primeFactors hp⟩

def mainArcDecay (p : ℕ) : ℝ := 1 / (p:ℝ)^((3:ℝ)/2)

lemma mainArcDecay_pos (p : ℕ) : 0 ≤ mainArcDecay p := by unfold mainArcDecay; positivity

lemma mainArcDecay_sum : Summable mainArcDecay :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)

lemma mainArcDecay_eq (p : ℕ) : mainArcDecay p = √(p:ℝ)/(p:ℝ)^2 := by
  by_cases h : p = 0
  · simp [h,mainArcDecay,Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)]
  have hp : 0 < (p:ℝ) := by positivity
  rw [mainArcDecay,Real.sqrt_eq_rpow,div_eq_div_iff (by positivity) (by positivity),one_mul,
    ← Real.rpow_add hp,show (1:ℝ)/2+3/2 = 2 by norm_num, Real.rpow_two]

lemma mainArcDecay_ratio (p : ℕ) : (1 / √(p:ℝ))/(p:ℝ) = mainArcDecay p := by
  by_cases h : p = 0
  · simp [h,mainArcDecay_eq]
  have hp : 0 < (p:ℝ) := by positivity
  rw [mainArcDecay_eq, div_div,div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [congrArg (fun t => t*(p:ℝ)) (Real.sq_sqrt hp.le)]

def mainArcConstant (D : ℝ) := Real.exp (∑' p, D * mainArcDecay p)

lemma mainArcConstant_pos (D : ℝ) : 0 < mainArcConstant D := Real.exp_pos _

lemma mainArcDecay_product (u : Finset ℕ) {D : ℝ} (hd : 0 ≤ D) :
    (∏ p ∈ u, (1 + D * mainArcDecay p)) ≤ mainArcConstant D := by
  have hp (p : ℕ) := mul_nonneg hd (mainArcDecay_pos p)
  exact (Real.prod_one_add_le_exp_sum u hp).trans
    (Real.exp_le_exp.mpr ((mainArcDecay_sum.mul_left D).sum_le_tsum _ (fun p _ => hp p)))

end GoldbachReview
end
