import MainArcLocal

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {p m n q l N : ℕ}


def mainArcDelta (N : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n ∣ N then (n:ℂ) else 0, by simp⟩

lemma mainArcDelta_apply (N n : ℕ) :
    mainArcDelta N n = if n ∣ N then (n:ℂ) else 0 := rfl

lemma mainArcDelta_mult (N : ℕ) : (mainArcDelta N).IsMultiplicative := by
  refine ⟨by simp [mainArcDelta_apply], ?_⟩
  intro a b hc
  have h : a*b ∣ N ↔ a ∣ N ∧ b ∣ N :=
    ⟨fun t => ⟨dvd_of_mul_right_dvd t,dvd_of_mul_left_dvd t⟩,
      fun t => hc.mul_dvd_of_dvd_of_dvd t.1 t.2⟩
  simp only [mainArcDelta_apply,h,Nat.cast_mul]
  by_cases ha : a ∣ N <;> by_cases hb : b ∣ N <;> simp [ha,hb]

def mainArcRam (N : ℕ) : ArithmeticFunction ℂ :=
  (μ : ArithmeticFunction ℂ) * mainArcDelta N

lemma mainArcRam_mult (N : ℕ) : (mainArcRam N).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (mainArcDelta_mult N)

lemma mainArcRam_divisors (N l : ℕ) :
    mainArcRam N l = ∑ h ∈ l.divisors, (μ h:ℂ) * mainArcDelta N (l/h) := by
  rw [mainArcRam, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun h s => ((μ : ArithmeticFunction ℂ) h) * mainArcDelta N s)]
  rfl

theorem mainArcRam_center (N : ℕ) (hl : 0 < l) :
    mainArcRam N l = majorCenter 1 l N := by
  rw [major_center_mobius Nat.one_pos hl,mainArcRam_divisors]
  simp only [majorOrthogonal,one_mul,Int.natCast_dvd_natCast,mainArcDelta_apply]

lemma mainArcRam_prime (N : ℕ) (hp : p.Prime) :
    mainArcRam N p = if p ∣ N then (p:ℂ)-1 else -1 := by
  rw [mainArcRam_divisors,hp.divisors,sum_pair hp.ne_one.symm,
    Nat.div_one,Nat.div_self hp.pos,moebius_apply_prime hp]
  simp [mainArcDelta_apply]
  split <;> ring


def mainArcCoeff (N q : ℕ) : ArithmeticFunction ℂ :=
  (μ : ArithmeticFunction ℂ) * mainArcShift N q

lemma mainArcCoeff_mult (N q : ℕ) : (mainArcCoeff N q).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (mainArcShift_mult N q)

lemma mainArcCoeff_sum (N q n : ℕ) :
    (∑ d ∈ n.divisors, mainArcCoeff N q d) = mainArcShift N q n := by
  rw [← coe_mul_zeta_apply, mainArcCoeff, mul_comm (μ : ArithmeticFunction ℂ),
    mul_assoc, coe_moebius_mul_coe_zeta, mul_one]

lemma mainArcCoeff_pp (N q : ℕ) (hp : p.Prime) (k : ℕ) :
    mainArcCoeff N q (p^(k+1)) =
      mainArcShift N q (p^(k+1)) - mainArcShift N q (p^k) := by
  rw [← mainArcCoeff_sum, ← mainArcCoeff_sum N q (p^k),
    Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp,
    sum_range_succ,add_sub_cancel_left]

lemma mainArcCoeff_prime (N q : ℕ) (hp : p.Prime) :
    mainArcCoeff N q p =
      if p ∣ q then 0 else (localFactor N p:ℂ) - 1 := by
  have h := mainArcCoeff_pp N q hp 0
  rw [mainArcShift_pp N q hp Nat.one_pos, pow_zero, (mainArcShift_mult N q).map_one,
    zero_add, pow_one] at h
  rw [h]
  split <;> simp

end GoldbachReview
end
