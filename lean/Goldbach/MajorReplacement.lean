import MajorContinuous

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


variable {t : ℝ}

def majorReplacement (X T t : ℝ) (q a N : ℕ) :=
  ∑ s ∈ Icc 1 ⌊T⌋₊, majorContribution X T t q s a N

def majorReplacementBound (X T : ℝ) (q : ℕ) :=
  ∑ s ∈ Icc 1 ⌊T⌋₊, majorTermBound X T q s

lemma major_replacement_point (x1 : 1 ≤ X) (tp : 0 ≤ T)
    (u : |t| ≤ T/(2*X)) (qp : 0 < q) (qx : (q:ℝ) ≤ 2*X)
    (ha : a.Coprime q) (N : ℕ) :
    ‖majorReplacement X T t q a N‖ ≤ majorReplacementBound X T q :=
  norm_sum_le_of_le _ fun _ h => major_contribution_bound x1 tp u qp qx (mem_Icc.mp h).1 ha N

lemma major_replacement_sum (xp : 0 < X) (tp : 0 ≤ T)
    {D : ℝ} (dp : 0 ≤ D)
    (h : ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ T →
      (∑ q ∈ moduli X θ, tau q^b * ((q:ℝ) * majorPairBound X T q s)) ≤ D) :
    (∑ q ∈ moduli X θ, tau q^b * majorReplacementBound X T q) ≤
      T*(2*T^2/X*D) := by
  unfold majorReplacementBound majorTermBound
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _s ∈ Icc 1 ⌊T⌋₊, 2*T^2/X*D := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨sp,sl⟩ := mem_Icc.mp hs
      have su := (Nat.cast_le.mpr sl).trans (Nat.floor_le tp)
      simp only [mul_left_comm (tau _^b) (2*T^2/X),← mul_sum]
      exact mul_le_mul_of_nonneg_left (h s sp su) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le tp) (by positivity)

lemma major_replacement_absorb (xp : 0 < X) (lp : 2 ≤ log X) (A P : ℝ) :
    log X^P*(2*(log X^P)^2/X*(X^2/log X^(A+3*P+1))) ≤ X/log X^A := by
  have lg : 0 < log X := by linarith
  rw [rpow_add_one lg.ne',rpow_add lg,mul_comm 3 P,rpow_mul lg.le]
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
  field_simp
  exact lp

/-- The full post-inversion replacement error, including the Mobius
    coefficient, summation over s, integration, and arbitrary real row
    weight. The same majorant works for all modulations and residues. -/
theorem major_replacement (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P)
    (bp : 0 ≤ b) (ap : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, let T := log X^P;
    (∀ q ∈ moduli X θ, 0 ≤ majorReplacementBound X T q ∧
      ∀ (a N : ℕ) (t : ℝ), a.Coprime q → |t| ≤ T/(2*X) →
        ‖majorReplacement X T t q a N‖ ≤ majorReplacementBound X T q) ∧
    (∑ q ∈ moduli X θ, tau q^b * majorReplacementBound X T q) ≤ X/log X^A := by
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    major_pair_budget tp tu pp bp (by positivity : 0 ≤ A+3*P+1)] with X x1 lg t
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have u : 0 ≤ log X^P := by positivity
  refine ⟨?_,(major_replacement_sum xp u (by positivity) t).trans
    (major_replacement_absorb xp lg A P)⟩
  intro q hq
  obtain ⟨qp,qb⟩ := mem_Icc.mp hq
  have v : (q:ℝ) ≤ X := (Nat.cast_le.mpr qb).trans
    ((Nat.floor_le (by positivity)).trans (rpow_le_self_of_one_le x1 (by linarith)))
  refine ⟨(norm_nonneg _).trans (major_replacement_point (t:=0) x1 u
    (by rw [abs_zero]; positivity) qp (by linarith) (Nat.coprime_one_left q) 0),?_⟩
  intro a N t ha hy
  exact major_replacement_point x1 u hy qp (by linarith) ha N

end GoldbachReview
end
