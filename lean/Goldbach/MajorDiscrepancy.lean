import MajorRange
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovMaximal

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.PrimeDistribution

variable {q a N s : ℕ} {x y X θ b A B P : ℝ}


lemma major_delta_nonneg (xp : 0 ≤ x) (hq : 1 ≤ q) :
    0 ≤ maximalPsiAPError x q :=
  (maxPsiAPError_nonneg 0 q).trans (maxPsiAPError_le_maximalPsiAPError le_rfl xp hq)

lemma major_psi_bound (yp : 0 ≤ y) (yx : y ≤ x) (hq : 1 ≤ q) (qx : (q:ℝ) ≤ x)
    (a : ℕ) : psiAP y q a ≤ 2*x/q * log x := by
  let S := (Icc 1 ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])
  have x1 : 1 ≤ x := (show (1:ℝ) ≤ q by exact_mod_cast hq).trans qx
  calc
    _ ≤ ∑ _n ∈ S, log x := by
      refine sum_le_sum fun n hn => ArithmeticFunction.vonMangoldt_le_log.trans ?_
      obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hn).1
      exact log_le_log (by positivity)
        ((Nat.cast_le.mpr u).trans ((Nat.floor_le yp).trans yx))
    _ = (S.card:ℝ) * log x := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (major_congruence_real hq qx ((Nat.floor_le yp).trans yx) a) (log_nonneg x1)

lemma major_main_bound (yp : 0 ≤ y) (yx : y ≤ x) (hq : 1 ≤ q) :
    y/q.totient ≤ x*tau q/q := by
  have tp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_div_iff₀ tp (by positivity : 0 < (q:ℝ)),mul_assoc]
  exact mul_le_mul yx (major_totient_tau hq) (by positivity) (yp.trans yx)

theorem major_delta_trivial (lg : 1 ≤ log x) (hq : 1 ≤ q) (qx : (q:ℝ) ≤ x) :
    maximalPsiAPError x q ≤ 3*log x*x*tau q/q := by
  have x1 : (1:ℝ) ≤ x := (show (1:ℝ) ≤ q by exact_mod_cast hq).trans qx
  have xp : 0 < x := by linarith
  have p := tau_ge_one_major hq
  have lp := log_nonneg x1
  unfold maximalPsiAPError
  apply csSup_le ((Set.nonempty_Icc.mpr xp.le).image _)
  rintro z ⟨y,⟨yp,yx⟩,rfl⟩
  change maxPsiAPError y q ≤ _
  rw [maxPsiAPError,dite_eq_left hq,sup'_le_iff]
  intro a _
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (psiAP_nonneg _ _ _),abs_of_nonneg (by positivity : 0 ≤ y/q.totient)]
  refine (add_le_add (major_psi_bound yp yx hq qx a) (major_main_bound yp yx hq)).trans ?_
  calc
    _ ≤ 2*x/q*log x*tau q + x*tau q/q*log x :=
      add_le_add (le_mul_of_one_le_right (by positivity) p)
        (le_mul_of_one_le_right (by have := zero_le_one.trans p; positivity) lg)
    _ = _ := by ring

theorem major_delta_BV (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∑ q ∈ Icc 1 ⌊x^θ*(log x)^P⌋₊, maximalPsiAPError x q ≤ x/log x^A := by
  obtain ⟨B,bp,C,cp,h⟩ := bombieriVinogradov_maximal (A+1)
  filter_upwards [major_BV_range tp tu pp bp,eventually_ge_atTop 2,
    tendsto_log_atTop.eventually (eventually_ge_atTop C)] with x r hx t
  have lp := cp.trans_le t
  refine (h hx r.1 r.2.1).trans ?_
  rw [rpow_add_one lp.ne']
  calc
    _ ≤ log x*x/(log x^A*log x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right t (by linarith)) (by positivity)
    _ = _ := by field_simp

end GoldbachReview
end
