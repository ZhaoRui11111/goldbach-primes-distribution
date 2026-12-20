import MainArcInfinite

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {p m n q l N : ℕ}


open LixiangAnalyticNumberTheory.AnalyticTools.Summation

def mainArcSquareWeight (d : ℕ) := 8 / √(d:ℝ)

lemma mainArcSquareWeight_nonneg (d : ℕ) : 0 ≤ mainArcSquareWeight d := by
  unfold mainArcSquareWeight; positivity

lemma mainArcPrimeWeight_bound (hp : p.Prime) :
    (1 + mainArcPrimeWeight p)^2 ≤ 1 + mainArcSquareWeight p := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu : 1 ≤ √(p:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
  unfold mainArcPrimeWeight mainArcSquareWeight
  field_simp
  nlinarith

lemma mainArcEnvelope_sq (hN : 0 < N) :
    mainArcEnvelope N ^ 2 ≤ ∑ d ∈ N.divisors, mainArcSq mainArcSquareWeight d := by
  have hp : ∀ p ∈ N.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  rw [mainArcEnvelope,← prod_pow]
  refine (prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ h => mainArcPrimeWeight_bound (hp _ h))).trans ?_
  rw [← mainArcSq_product _ hp]
  refine sum_le_sum_of_subset_of_nonneg ?_
    (fun n _ _ => mainArcSq_nonneg mainArcSquareWeight_nonneg n)
  intro n hn
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hn).trans (Nat.prod_primeFactors_dvd N),
    hN.ne'⟩

lemma mainArcSquareWeight_div (d : ℕ) :
    mainArcSq mainArcSquareWeight d / d =
    mainArcSq (fun p => 8 * mainArcDecay p) d := by
  rw [mainArcSq_apply,mainArcSq_apply]
  split
  · rename_i hs
    conv_lhs => arg 2; rw [← Nat.prod_primeFactors_of_squarefree hs,Nat.cast_prod]
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [← mainArcDecay_ratio,mainArcSquareWeight]
    ring
  · rw [zero_div]

lemma mainArcSquareWeight_harmonic (k : ℕ) :
    (∑ d ∈ Icc 1 k, mainArcSq mainArcSquareWeight d / d) ≤ mainArcConstant 8 := by
  have hp (p : ℕ) := mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mainArcDecay_pos p)
  simp only [mainArcSquareWeight_div]
  refine le_trans ?_ ((mainArcSq_bound hp (k+1)).trans (mainArcDecay_product _ (by norm_num)))
  exact sum_le_sum_of_subset_of_nonneg (fun d hd =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hd).2)) (fun d _ _ => mainArcSq_nonneg hp d)

lemma mainArcEnvelope_moment (k : ℕ) :
    (∑ n ∈ Icc 1 k, mainArcEnvelope n ^ 2) ≤ k * mainArcConstant 8 := by
  refine (sum_le_sum (fun n hn => mainArcEnvelope_sq (mem_Icc.mp hn).1)).trans ?_
  have he (n : ℕ) (hn : n ∈ Icc 1 k) :
      n.divisors.filter (fun d => d ≤ k) = n.divisors :=
    filter_true_of_mem (fun _ hd =>
      (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hn).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mainArcSquareWeight_harmonic k) (Nat.cast_nonneg _))
  calc
    _ = ∑ d ∈ Icc 1 k, ∑ _m ∈ Icc 1 (k/d), mainArcSq mainArcSquareWeight d := by
      rw [← sum_Icc_divisors_mul k k (fun d _ => mainArcSq mainArcSquareWeight d)]
      exact sum_congr rfl fun n hn => by rw [he n hn]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← mul_div_assoc]
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      rw [le_div_iff₀ (by positivity : 0 < (d:ℝ)),mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.div_mul_le_self k d)
        (mainArcSq_nonneg mainArcSquareWeight_nonneg _)

/-- The second moment is uniform in the natural upper endpoint. -/
theorem mainArcH_second_moment (k : ℕ) :
    (∑ n ∈ Icc 1 k, mainArcH n ^ 2) ≤ mainArcConstant 4 ^ 2 * (k * mainArcConstant 8) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mainArcEnvelope_moment k) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mainArcH_nonneg n) (mainArcH_bound (mem_Icc.mp hn).1) _

end GoldbachReview
end
