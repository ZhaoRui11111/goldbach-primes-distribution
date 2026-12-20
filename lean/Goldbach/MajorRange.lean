import MajorArithmetic

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview


variable {P B θ b A x : ℝ}

/-- Upper range for the BV input at any fixed logarithmic precision. -/
theorem major_BV_range (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P) (bp : 0 ≤ B) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x^θ * (log x)^P ∧
      x^θ * (log x)^P ≤ √x / (log x)^B ∧ x^θ * (log x)^P ≤ x := by
  have d : 0 < 1/2-θ := by linarith
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop (P+B) d).bound zero_lt_one] with x hx hl h
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos lp _),
    abs_of_pos (rpow_pos_of_pos xp _),one_mul] at h
  have m : x^θ * (log x)^P ≤ √x / (log x)^B := by
    rw [le_div_iff₀ (by positivity : 0 < (log x)^B),mul_assoc,← rpow_add lp,sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x^θ)).trans_eq ?_
    rw [← rpow_add xp]
    congr 1
    ring
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_rpow hx.le tp) (one_le_rpow hl pp),m,?_⟩
  refine m.trans ((div_le_self (sqrt_nonneg _) (one_le_rpow hl bp)).trans ?_)
  rw [sqrt_eq_rpow]
  exact rpow_le_self_of_one_le hx.le (by norm_num)

/-- A weighted square-mean reduction for an arbitrary nonnegative discrepancy. -/
lemma major_Cauchy (S : Finset ℕ) (E : ℕ → ℝ) (p : ∀ q ∈ S, 0 ≤ E q) (b : ℝ) :
    (∑ q ∈ S, tau q^b * E q)^2 ≤
    (∑ q ∈ S, (tau q^b)^2 * E q) * ∑ q ∈ S, E q := by
  have t := sum_mul_sq_le_sq_mul_sq S (fun q => tau q^b*√(E q)) (fun q => √(E q))
  have u : (∑ q ∈ S, (tau q^b*√(E q))*√(E q)) = ∑ q ∈ S, tau q^b * E q :=
    sum_congr rfl fun q h => by rw [mul_assoc,← sq,sq_sqrt (p q h)]
  have v : (∑ q ∈ S, (tau q^b*√(E q))^2) = ∑ q ∈ S, (tau q^b)^2 * E q :=
    sum_congr rfl fun q h => by rw [mul_pow,sq_sqrt (p q h)]
  have w : (∑ q ∈ S, √(E q)^2) = ∑ q ∈ S, E q :=
    sum_congr rfl fun q h => sq_sqrt (p q h)
  rw [u,v,w] at t
  exact t

def majorLoss (k : ℕ) (x : ℝ) := 3*log x * (1+log x)^(2^k:ℕ)

lemma majorLoss_bound (k : ℕ) : LogBound (majorLoss k) :=
  ((LogBound.const (by norm_num : (0:ℝ) ≤ 3)).mul LogBound.lg).mul
    (((LogBound.const zero_le_one).add LogBound.lg).pow (2^k))

lemma major_tau_square {k q : ℕ} (p : 0 < q) (bk : 2*b+1 ≤ k) :
    (tau q^b)^2 * tau q ≤ tau q^k := by
  have u := tau_ge_one_major p
  have t : 0 < tau q := by linarith
  rw [← rpow_mul_natCast t.le,← rpow_add_one t.ne',← rpow_natCast (tau q) k]
  exact rpow_le_rpow_of_exponent_le u (by push_cast; linarith)

lemma major_high_moment {N k : ℕ} (x1 : 1 ≤ x) (lg : 1 ≤ log x)
    (nx : (N:ℝ) ≤ x) (E : ℕ → ℝ)
    (trivial : ∀ q ∈ Icc 1 N, E q ≤ 3*log x*x*tau q/q)
    (bk : 2*b+1 ≤ k) :
    (∑ q ∈ Icc 1 N, (tau q^b)^2 * E q) ≤ x * majorLoss k x := by
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  calc
    _ ≤ ∑ q ∈ Icc 1 N, (3*log x*x) * (tau q^k/q) := by
      refine sum_le_sum fun q h => ?_
      have p : 0 < q := (mem_Icc.mp h).1
      refine (mul_le_mul_of_nonneg_left (trivial q h) (sq_nonneg _)).trans ?_
      rw [← mul_div_assoc,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (major_tau_square p bk) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (major_harmonic x1 N nx k) (by positivity :
        0 ≤ 3*log x*x)).trans_eq ?_
      unfold majorLoss
      ring

lemma major_weighted_transfer {N k : ℕ} {C : ℝ} (x1 : 1 ≤ x) (lg : 1 ≤ log x)
    (nx : (N:ℝ) ≤ x) (E : ℕ → ℝ) (ep : ∀ q ∈ Icc 1 N, 0 ≤ E q)
    (trivial : ∀ q ∈ Icc 1 N, E q ≤ 3*log x*x*tau q/q)
    (bk : 2*b+1 ≤ k) (loss : majorLoss k x ≤ log x^C)
    (mass : (∑ q ∈ Icc 1 N, E q) ≤ x/log x^(C+2*A)) :
    (∑ q ∈ Icc 1 N, tau q^b * E q) ≤ x/log x^A := by
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  have lo := (major_high_moment x1 lg nx E trivial bk).trans (mul_le_mul_of_nonneg_left loss xp.le)
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ x/log x^A)
  refine (major_Cauchy (Icc 1 N) E ep b).trans ((mul_le_mul lo mass
    (sum_nonneg ep) (by positivity)).trans_eq ?_)
  rw [rpow_add lp, mul_comm 2 A, rpow_mul lp.le, rpow_two]
  field_simp

end GoldbachReview
end
