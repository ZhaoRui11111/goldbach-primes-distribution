import CircleGoals

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {p m n q l N : ℕ}


/-- The local factor product P_N(m), with the same normalization as (4). -/
def mainArcP (N m : ℕ) : ℂ :=
  (m:ℂ) * admissibleCount N m / (m.totient : ℂ)^2

lemma mainArcP_prod (N : ℕ) (hm : 0 < m) :
    mainArcP N m = ∏ p ∈ m.primeFactors, (localFactor N p : ℂ) := by
  have ht := congrArg (fun r : ℚ => (r:ℂ)) (Nat.totient_eq_mul_prod_factors m)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
    Rat.cast_one, Rat.cast_inv] at ht
  simp only [mainArcP, admissibleCount, localFactor, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, one_div, Complex.ofReal_inv, prod_div_distrib, prod_pow, ht, mul_pow]
  rw [← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne') : (m:ℂ)^2 ≠ 0)]

/-- Links the argument q*s to the base q even when q and s have common prime factors. -/
def mainArcShift (N q : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, if p ∣ q then (1:ℂ) else (localFactor N p:ℂ), by simp⟩

lemma mainArcShift_apply (N q : ℕ) (hn : 0 < n) :
    mainArcShift N q n =
    ∏ p ∈ n.primeFactors, if p ∣ q then (1:ℂ) else (localFactor N p:ℂ) :=
  ite_eq_right hn.ne'

lemma mainArcShift_mult (N q : ℕ) :
    (mainArcShift N q).IsMultiplicative := by
  refine ⟨by simp [mainArcShift_apply], ?_⟩
  intro a b hc
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [mainArcShift_apply _ _ (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)),
    mainArcShift_apply _ _ (Nat.pos_of_ne_zero ha), mainArcShift_apply _ _ (Nat.pos_of_ne_zero hb),
    hc.primeFactors_mul, prod_union hc.disjoint_primeFactors]

lemma mainArcShift_pp (N q : ℕ) (hp : p.Prime) (hn : 0 < n) :
    mainArcShift N q (p^n) = if p ∣ q then (1:ℂ) else (localFactor N p:ℂ) := by
  rw [mainArcShift_apply N q (pow_pos hp.pos n), Nat.primeFactors_pow p hn.ne',
    hp.primeFactors, prod_singleton]

lemma mainArcP_shift (N : ℕ) (hq : 0 < q) (hn : 0 < n) :
    mainArcP N (q*n) = mainArcP N q * mainArcShift N q n := by
  rw [mainArcP_prod N (Nat.mul_pos hq hn), mainArcP_prod N hq, mainArcShift_apply N q hn,
    Nat.primeFactors_mul hq.ne' hn.ne', ← prod_filter_of_ne (s:=n.primeFactors)
    (p:=fun p => ¬ p ∣ q) (by intro p _ h he; simp [he] at h)]
  have hd : Disjoint q.primeFactors (n.primeFactors.filter (fun p => ¬ p ∣ q)) :=
    disjoint_left.mpr fun _ he hf => (mem_filter.mp hf).2 (Nat.dvd_of_mem_primeFactors he)
  have hu : q.primeFactors ∪ n.primeFactors =
      q.primeFactors ∪ n.primeFactors.filter (fun p => ¬ p ∣ q) := by
    ext p
    simp only [mem_union,mem_filter,Nat.mem_primeFactors,hq.ne',ne_eq,not_false_eq_true]
    tauto
  rw [hu,prod_union hd]
  exact congrArg (_ * ·) (prod_congr rfl fun p hp => (ite_eq_right (mem_filter.mp hp).2).symm)

end GoldbachReview
end
