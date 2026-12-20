import MajorPrefixes

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.PrimeDistribution

variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}


def majorColumn (x β : ℝ) (q a : ℕ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊ with n ≡ a [MOD q], (Λ n:ℂ) * e (β*n)

def majorDensity (q a : ℕ) : ℂ := if a.Coprime q then (q.totient:ℂ)⁻¹ else 0

def majorModel (x β : ℝ) (q a : ℕ) :=
  majorDensity q a * ∫ t in (0:ℝ)..x, e (β*t)

lemma major_column_norm (x β : ℝ) (q a : ℕ) : ‖majorColumn x β q a‖ ≤ psiAP x q a := by
  refine norm_sum_le_of_le _ fun n _ => ?_
  rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- In a single non-unit residue class, all nonzero terms are powers
    of the same prime. The resulting bound does not depend on q. -/
theorem major_psi_nonunit (x1 : 1 ≤ x) (ha : ¬ a.Coprime q) : psiAP x q a ≤ log x := by
  obtain ⟨p,hp,pa,pq⟩ := Nat.Prime.not_coprime_iff_dvd.mp ha
  let S := (Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q])
  let U := S.filter fun n => Λ n ≠ 0
  let M := p^Nat.log p ⌊x⌋₊
  have sub : U ⊆ M.divisors := by
    intro n hn
    obtain ⟨m,nz⟩ := mem_filter.mp hn
    obtain ⟨l,e⟩ := mem_filter.mp m
    have u := (mem_Icc.mp l).2
    have pn : p ∣ n := (e.dvd_iff pq).mpr pa
    obtain ⟨r,k,rp,_,rfl⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp nz)
    have eq : p = r := (Nat.prime_dvd_prime_iff_eq hp rp).mp (hp.dvd_of_dvd_pow pn)
    subst r
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt u),
      pow_ne_zero _ hp.ne_zero⟩
  have mx : M ≤ ⌊x⌋₊ := Nat.pow_log_le_self _ (Nat.ne_of_gt ((Nat.one_le_floor_iff x).mpr x1))
  calc
    _ = ∑ n ∈ U, Λ n := (sum_filter_of_ne (s:=S) (fun _ _ nz => nz)).symm
    _ ≤ ∑ n ∈ M.divisors, Λ n :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = log M := ArithmeticFunction.vonMangoldt_sum
    _ ≤ _ := by
      have u : 0 < M := pow_pos hp.pos _
      exact log_le_log (by positivity)
        ((Nat.cast_le.mpr mx).trans (Nat.floor_le (zero_le_one.trans x1)))

lemma major_column_nonunit (x1 : 1 ≤ x) (ha : ¬ a.Coprime q) (β : ℝ) :
    ‖majorColumn x β q a - majorModel x β q a‖ ≤ log x := by
  rw [majorModel,majorDensity,ite_eq_right ha,zero_mul,sub_zero]
  exact (major_column_norm _ _ _ _).trans (major_psi_nonunit x1 ha)

end GoldbachReview
end
