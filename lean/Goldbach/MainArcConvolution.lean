import MainArcRam

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {p m n q l N : ℕ}


lemma mainArcRam_local (N : ℕ) (hp : p.Prime) :
    (localFactor N p:ℂ)-1 = mainArcRam N p / (p.totient:ℂ)^2 := by
  have h := congrArg (fun t : ℝ => (t:ℂ)) (factor_deviation N hp)
  rw [mainArcRam_prime N hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases hd : p ∣ N <;> simpa [hd] using h

/-- Evaluate the shifted Möbius convolution at all indices, including non-squarefree ones. -/
theorem mainArcCoeff_eq (N q l : ℕ) :
    mainArcCoeff N q l = if l.Coprime q then
      (μ l:ℂ)^2 * mainArcRam N l / (l.totient:ℂ)^2 else 0 := by
  induction l using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [(mainArcCoeff_mult N q).map_one, (mainArcRam_mult N).map_one]
  | prime_pow p k hp hk =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_cases hj : j = 0
    · subst j
      rw [pow_one, mainArcCoeff_prime N q hp, moebius_apply_prime hp,
        mainArcRam_local N hp]
      by_cases hd : p ∣ q <;> simp [hp.coprime_iff_not_dvd,hd]
    · rw [mainArcCoeff_pp N q hp j, mainArcShift_pp N q hp hk,
        mainArcShift_pp N q hp (Nat.pos_of_ne_zero hj), sub_self, moebius_apply_prime_pow hp hk.ne']
      simp [hj]
  | coprime a b _ _ hc ea eb =>
    rw [(mainArcCoeff_mult N q).map_mul_of_coprime hc,ea,eb,
      isMultiplicative_moebius.map_mul_of_coprime hc, (mainArcRam_mult N).map_mul_of_coprime hc,
      Nat.totient_mul hc, Nat.cast_mul, Int.cast_mul]
    simp only [Nat.coprime_mul_iff_left]
    split_ifs <;> first | solve | ring | tauto

lemma mainArcCoeff_divisors (N q l : ℕ) :
    mainArcCoeff N q l = ∑ h ∈ l.divisors, (μ h:ℂ) * mainArcShift N q (l/h) := by
  rw [mainArcCoeff, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun h s => ((μ : ArithmeticFunction ℂ) h) * mainArcShift N q s)]
  rfl

lemma mainArcCoeff_inversion (N q : ℕ) (T : ℝ) :
    (∑ s ∈ Icc 1 ⌊T⌋₊, majorMobius T s * mainArcShift N q s) =
    ∑ l ∈ Icc 1 ⌊T⌋₊, mainArcCoeff N q l := by
  simp only [mainArcCoeff_divisors,majorMobius,Nat.floor_div_natCast,sum_mul]
  exact (major_swap_divisors _ (fun h s => (μ h:ℂ) * mainArcShift N q s)).symm

def mainArcFinite (N q : ℕ) (T : ℝ) : ℂ :=
  (q:ℂ) / (q.totient:ℂ)^2 *
    ∑ l ∈ Icc 1 ⌊T⌋₊ with l.Coprime q, (μ l:ℂ)^2 * majorCenter 1 l N / (l.totient:ℂ)^2

lemma mainArcFinite_eq (N q : ℕ) (T : ℝ) :
    mainArcFinite N q T = (q:ℂ) / (q.totient:ℂ)^2 *
      ∑ l ∈ Icc 1 ⌊T⌋₊, mainArcCoeff N q l := by
  rw [mainArcFinite,sum_filter]
  exact congrArg (_ * ·) (sum_congr rfl fun l hl => by
    rw [mainArcCoeff_eq, mainArcRam_center N (mem_Icc.mp hl).1])

/-- Equation (4) of the revised manuscript. -/
theorem mainArc_four (hq : 0 < q) (ev : Even N) (T : ℝ) :
    (admissibleCount N q:ℂ)⁻¹ * (∑ s ∈ Icc 1 ⌊T⌋₊, majorMobius T s * mainArcP N (q*s)) =
    mainArcFinite N q T := by
  have hq' : (admissibleCount N q:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (admissibleCount_pos ev hq).ne'
  rw [mainArcFinite_eq, ← mainArcCoeff_inversion, mul_sum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [mainArcP_shift N hq (mem_Icc.mp hs).1, mainArcP]
  field_simp

end GoldbachReview
end
