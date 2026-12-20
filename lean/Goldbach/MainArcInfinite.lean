import MainArcRankin

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {p m n q l N : ℕ}


lemma mainArcCoeff_series (N q : ℕ) (hp : p.Prime) :
    (∑' k : ℕ, mainArcCoeff N q (p^k)) =
    if p ∣ q then (1:ℂ) else (localFactor N p:ℂ) := by
  have hz (k : ℕ) (hk : k ∉ ({0,1} : Finset ℕ)) : mainArcCoeff N q (p^k) = 0 := by
    simp only [mem_insert,mem_singleton,not_or] at hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.1
    rw [mainArcCoeff_pp N q hp,mainArcShift_pp N q hp (by omega),
      mainArcShift_pp N q hp (by omega),sub_self]
  rw [tsum_eq_sum hz,sum_pair (by decide : (0:ℕ) ≠ 1),pow_zero,pow_one,
    (mainArcCoeff_mult N q).map_one,mainArcCoeff_prime N q hp]
  split <;> ring

lemma mainArcP_hasProd (N : ℕ) (hq : 0 < q) :
    HasProd (fun p : Nat.Primes => if p.val ∣ q then (localFactor N p.val:ℂ) else 1)
      (mainArcP N q) := by
  let f := fun n : ℕ => if n ∣ q then (localFactor N n:ℂ) else 1
  rw [mainArcP_prod N hq]
  have he : (∏ p ∈ q.primeFactors, (localFactor N p:ℂ)) =
      ∏ p ∈ q.primeFactors.subtype Nat.Prime, f p.val := by
    rw [prod_subtype_of_mem f (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    exact prod_congr rfl fun _ hp => (ite_eq_left (Nat.dvd_of_mem_primeFactors hp)).symm
  rw [he]
  exact hasProd_prod_of_ne_finset_one fun p h => ite_eq_right (fun hd =>
    h (mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.property,hd,hq.ne'⟩)))


theorem mainArcCoeff_infinite (hN : 0 < N) (hq : 0 < q) :
    mainArcP N q * (∑' n, mainArcCoeff N q n) = (singular N:ℂ) := by
  have h := (mainArcP_hasProd N hq).mul
    ((mainArcCoeff_mult N q).eulerProduct_hasProd (mainArcCoeff_abs hN q))
  have e : (fun p : Nat.Primes =>
      (if p.val ∣ q then (localFactor N p.val:ℂ) else 1) *
        ∑' k : ℕ, mainArcCoeff N q (p.val^k)) =
      fun p : Nat.Primes => (localFactor N p.val:ℂ) := by
    funext p
    rw [mainArcCoeff_series N q p.property]
    split <;> simp
  rw [e] at h
  exact h.unique ((singular_product hN).map Complex.ofRealHom Complex.continuous_ofReal)

theorem mainArcCoeff_recover (hN : 0 < N) (hq : 0 < q) (ev : Even N) :
    (q:ℂ)/(q.totient:ℂ)^2 * (∑' l, mainArcCoeff N q l) =
    ((singular N / admissibleCount N q:ℝ):ℂ) := by
  rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr
    (admissibleCount_pos ev hq).ne'),← mainArcCoeff_infinite hN hq,mainArcP]
  ring

theorem mainArcFinite_tail (hN : 0 < N) (hq : 0 < q) (ev : Even N) {T : ℝ} (ht : 0 < T) :
    ‖mainArcFinite N q T - ((singular N / admissibleCount N q:ℝ):ℂ)‖ ≤
      (q:ℝ)/(q.totient:ℝ)^2 * (mainArcH N / √T) := by
  rw [mainArcFinite_eq,← mainArcCoeff_recover hN hq ev,← mul_sub,norm_mul,norm_div,norm_pow,
    Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (mainArcCoeff_tail hN q ht) (by positivity)

end GoldbachReview
end
