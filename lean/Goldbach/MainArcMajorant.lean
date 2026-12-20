import MainArcEulerBound

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {p m n q l N : ℕ}


def mainArcWeight (N p : ℕ) : ℝ :=
  if p ∣ N then 2 / √(p:ℝ) else 4 * mainArcDecay p

lemma mainArcWeight_nonneg (N p : ℕ) : 0 ≤ mainArcWeight N p := by
  unfold mainArcWeight
  split
  · positivity
  · exact mul_nonneg (by norm_num) (mainArcDecay_pos _)

lemma mainArcCoeff_prime_bound (N : ℕ) (hp : p.Prime) :
    √(p:ℝ) * ‖mainArcCoeff N 1 p‖ ≤ mainArcWeight N p := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hu : 0 < (p:ℝ) - 1 := by linarith
  have he : (localFactor N p:ℂ)-1 = ((localFactor N p-1:ℝ):ℂ) := by simp
  rw [mainArcCoeff_prime N 1 hp,ite_eq_right (Nat.Prime.not_dvd_one hp),he,
    Complex.norm_real,Real.norm_eq_abs,factor_deviation N hp, abs_div,abs_of_nonneg (sq_nonneg ((p:ℝ)-1)),
    mainArcWeight]
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd,ite_eq_left hd,abs_of_pos hu]
    field_simp
    nlinarith [Real.sq_sqrt hp0.le]
  · rw [ite_eq_right hd,ite_eq_right hd, abs_neg,abs_one,mainArcDecay_eq]
    rw [← mul_div_assoc,mul_one,← mul_div_assoc,mul_comm (4:ℝ)]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))


def mainArcRankin (N l : ℕ) : ℝ := √(l:ℝ) * ‖mainArcCoeff N 1 l‖

lemma mainArcRankin_nonneg (N l : ℕ) : 0 ≤ mainArcRankin N l := by
  unfold mainArcRankin; positivity

lemma mainArcRankin_bound (N l : ℕ) :
    mainArcRankin N l ≤ mainArcSq (mainArcWeight N) l := by
  unfold mainArcRankin
  induction l using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [(mainArcCoeff_mult N 1).map_one,(mainArcSq_mult (mainArcWeight N)).map_one]
  | prime_pow p k hp hk =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_cases hj : j = 0
    · subst j
      rw [pow_one,mainArcSq_prime _ hp]
      exact mainArcCoeff_prime_bound N hp
    · rw [mainArcCoeff_pp N 1 hp j,mainArcShift_pp N 1 hp hk,
        mainArcShift_pp N 1 hp (Nat.pos_of_ne_zero hj),sub_self,norm_zero,mul_zero]
      exact mainArcSq_nonneg (mainArcWeight_nonneg _) _
  | coprime a b _ _ hc ea eb =>
    rw [(mainArcCoeff_mult N 1).map_mul_of_coprime hc,(mainArcSq_mult _).map_mul_of_coprime hc,
      norm_mul,Nat.cast_mul,Real.sqrt_mul (by positivity),mul_mul_mul_comm]
    exact mul_le_mul ea eb (by positivity) (mainArcSq_nonneg (mainArcWeight_nonneg _) _)

def mainArcPrimeWeight (p : ℕ) := 2 / √(p:ℝ)

def mainArcEnvelope (N : ℕ) :=
  ∏ p ∈ N.primeFactors, (1 + mainArcPrimeWeight p)

lemma mainArcEnvelope_bound (hN : 0 < N) (u : Finset ℕ) (hu : ∀ p ∈ u, p.Prime) :
    (∏ p ∈ u, (1 + mainArcWeight N p)) ≤ mainArcConstant 4 * mainArcEnvelope N := by
  rw [← prod_filter_mul_prod_filter_not u (fun p => ¬ p ∣ N)]
  apply mul_le_mul _ _ (prod_nonneg (fun p _ => add_nonneg zero_le_one (mainArcWeight_nonneg N p)))
    (mainArcConstant_pos _).le
  · refine le_trans ?_ (mainArcDecay_product (u.filter (fun p => ¬p ∣ N)) (by norm_num))
    exact le_of_eq (prod_congr rfl fun p hp => by rw [mainArcWeight,ite_eq_right (mem_filter.mp hp).2])
  · let v := u.filter (fun p => ¬¬p ∣ N)
    have hv : v ⊆ N.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨hu p (mem_filter.mp hp).1,not_not.mp (mem_filter.mp hp).2,hN.ne'⟩
    unfold mainArcEnvelope
    rw [← prod_sdiff hv]
    have one : 1 ≤ ∏ p ∈ N.primeFactors \ v, (1 + mainArcPrimeWeight p) :=
      one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by unfold mainArcPrimeWeight; positivity)
    refine le_trans ?_ (le_mul_of_one_le_left (prod_nonneg (fun _ _ => by unfold mainArcPrimeWeight; positivity)) one)
    exact le_of_eq (prod_congr rfl fun p hp => by rw [mainArcWeight,
      ite_eq_left (Nat.dvd_of_mem_primeFactors (hv hp)),mainArcPrimeWeight])

end GoldbachReview
end
