import MajorPair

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


def majorPairBound (X T : ℝ) (q s : ℕ) :=
  majorCost X T (q*s) * (2*(2*X)/q * log (2*X) + 2*X/(q.totient:ℝ))

lemma major_pair_scale (x1 : 1 ≤ X) (lg : 1 ≤ log (2*X)) (qp : 1 ≤ q) :
    (q:ℝ) * (2*(2*X)/q * log (2*X) + 2*X/(q.totient:ℝ)) ≤
      6*log (2*X)*X*tau q := by
  have xp : 0 < X := by linarith
  have lp : 0 < log (2*X) := by linarith
  have p := tau_ge_one_major qp
  have u : 0 < tau q := by linarith
  have h : 2*X/q.totient ≤ (2*X)*tau q/q :=
    major_main_bound (by positivity) le_rfl qp
  have t : 0 < (q:ℝ) := by exact_mod_cast qp
  rw [mul_add]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h t.le)).trans ?_
  calc
    _ = 4*log (2*X)*X + 2*X*tau q := by field_simp; ring
    _ ≤ 4*log (2*X)*X*tau q + 2*X*tau q*log (2*X) :=
      add_le_add (le_mul_of_one_le_right (by positivity) p)
        (le_mul_of_one_le_right (by positivity) lg)
    _ = _ := by ring

lemma major_cost_pos (x1 : 1 ≤ X) (tp : 0 ≤ T) (qp : 1 ≤ q) :
    0 ≤ majorCost X T q := by
  have d : 0 ≤ majorDelta X q := major_delta_nonneg (by linarith) qp
  exact add_nonneg (mul_nonneg (by positivity) d) (log_nonneg (by linarith))

lemma major_pair_budget_point (x1 : 1 ≤ X) (lg : 1 ≤ log (2*X)) (tp : 0 ≤ T)
    (qp : 1 ≤ q) (sp : 1 ≤ s) (b : ℝ) :
    tau q^b * ((q:ℝ) * majorPairBound X T q s) ≤
      6*log (2*X)*X * (tau q^(b+1)*majorCost X T (q*s)) := by
  have p : 0 < tau q := lt_of_lt_of_le zero_lt_one (tau_ge_one_major qp)
  have t := major_cost_pos x1 tp (Nat.mul_pos qp sp)
  unfold majorPairBound
  rw [mul_left_comm (q:ℝ),rpow_add_one p.ne']
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (major_pair_scale x1 lg qp) t) (by positivity : 0 ≤ tau q^b)).trans_eq ?_
  ring

theorem major_pair_budget (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P)
    (bp : 0 ≤ b) (ap : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ (log X)^P →
      (∑ q ∈ moduli X θ, tau q^b * ((q:ℝ) * majorPairBound X ((log X)^P) q s)) ≤
        X^2/log X^A := by
  obtain ⟨C,cp,l⟩ := (LogBound.const (by norm_num : (0:ℝ) ≤ 6)).mul LogBound.twice
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    l,major_cost_weighted tp tu pp (by positivity : 0 ≤ b+1) (by positivity : 0 ≤ C+A)]
    with X x1 m h e
  intro s sp su
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have lg := m.trans (log_le_log xp (by linarith : X ≤ 2*X))
  have t := sum_le_sum (s:=moduli X θ) (fun q hq =>
    major_pair_budget_point x1 lg (by positivity : 0 ≤ (log X)^P)
      (mem_Icc.mp hq).1 sp b)
  rw [← mul_sum] at t
  have u : 0 ≤ 6*log (2*X) := h.1
  refine t.trans ((mul_le_mul_of_nonneg_left (e s sp su) (mul_nonneg u xp.le)).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.2 xp.le)
    (by positivity : 0 ≤ X/log X^(C+A))).trans_eq ?_
  rw [rpow_add lp]
  field_simp

end GoldbachReview
end
