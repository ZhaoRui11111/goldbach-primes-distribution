import FromMoments


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

def excluded (N p : ℕ) : ℝ := if p ∣ N then 1 else 2
def localDensity (N p : ℕ) : ℝ := 1 - excluded N p / p
def localFactor (N p : ℕ) : ℝ := localDensity N p / (1-1/(p:ℝ))^2
def singular (N : ℕ) : ℝ := ∏' p : Nat.Primes, localFactor N p.val
def admissibleCount (N q : ℕ) : ℝ := q * ∏ p ∈ q.primeFactors, localDensity N p

variable {N q p : ℕ}

lemma density_pos (even : Even N) (hp : p.Prime) : 0 < localDensity N p := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : 0 < (p:ℝ) := by linarith
  rw [localDensity, sub_pos, div_lt_iff₀ pp, one_mul, excluded]
  split
  · linarith
  · rename_i h
    have np : p ≠ 2 := fun e => h (e.symm ▸ even_iff_two_dvd.mp even)
    exact_mod_cast (show 2 < p by have := hp.two_le; omega)

theorem admissibleCount_pos (even : Even N) (hq : 0 < q) : 0 < admissibleCount N q := by
  apply mul_pos (by exact_mod_cast hq : 0 < (q:ℝ))
  exact prod_pos fun _ h => density_pos even (Nat.mem_primeFactors.mp h).1

lemma factor_pos (even : Even N) (hp : p.Prime) : 0 < localFactor N p := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have t : 0 < 1-1/(p:ℝ) := by
    rw [sub_pos, div_lt_iff₀ (by linarith : 0 < (p:ℝ))]; linarith
  exact div_pos (density_pos even hp) (sq_pos_of_pos t)

lemma factor_deviation (N : ℕ) (hp : p.Prime) :
    localFactor N p - 1 =
      (if p ∣ N then (p:ℝ)-1 else -1)/((p:ℝ)-1)^2 := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : 0 < (p:ℝ) := by linarith
  have pd : 0 < (p:ℝ)-1 := by linarith
  unfold localFactor localDensity excluded
  rw [show 1-1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp]
  split <;> field_simp <;> ring

theorem singular_summable (hN : 0 < N) :
    Summable (fun p : Nat.Primes => ‖localFactor N p.val - 1‖) := by
  have h := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective
    Nat.Primes.coe_nat_injective
  refine Summable.of_norm_bounded (h.mul_left (4*(N:ℝ))) ?_
  rintro ⟨p,hp⟩
  change ‖‖localFactor N p - 1‖‖ ≤ 4*(N:ℝ)*(1/(p:ℝ)^2)
  rw [norm_norm, Real.norm_eq_abs, factor_deviation N hp, abs_div, abs_of_nonneg (sq_nonneg ((p:ℝ)-1))]
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : 0 < (p:ℝ) := by linarith
  have pd : 0 < (p:ℝ)-1 := by linarith
  have b : |if p ∣ N then (p:ℝ)-1 else -1| ≤ (N:ℝ) := by
    split
    · rename_i h
      rw [abs_of_pos pd]
      have : (p:ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN h
      linarith
    · rw [abs_neg,abs_one]
      exact_mod_cast hN
  refine (div_le_div_of_nonneg_right b (sq_nonneg _)).trans ?_
  have sq : (p:ℝ)^2 ≤ 4*((p:ℝ)-1)^2 := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left sq (show 0 ≤ (N:ℝ) by positivity)]

theorem singular_product (hN : 0 < N) :
    HasProd (fun p : Nat.Primes => localFactor N p.val) (singular N) := by
  have h := multipliable_one_add_of_summable (singular_summable hN)
  simp only [add_sub_cancel] at h
  exact h.hasProd

theorem singular_pos (hN : 0 < N) (even : Even N) : 0 < singular N := by
  have t : ∀ p : Nat.Primes, 1 + (localFactor N p.val - 1) ≠ 0 := by
    intro p
    rw [add_sub_cancel]
    exact (factor_pos even p.property).ne'
  have nz := tprod_one_add_ne_zero_of_summable t (singular_summable hN)
  simp only [add_sub_cancel] at nz
  exact lt_of_le_of_ne (tprod_nonneg fun p => (factor_pos even p.property).le) nz.symm

end
end GoldbachReview
