import MajorColumn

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


lemma major_weight_sum (x1 : 1 ≤ X) (tu : θ < 1/2) (b : ℝ) :
    (∑ q ∈ moduli X θ, tau q^b) ≤ X^θ * (1+log X)^(2^⌈b⌉₊:ℕ) := by
  have xp : 0 < X := by linarith
  have le : (⌊X^θ⌋₊:ℝ) ≤ X^θ := Nat.floor_le (by positivity)
  have n := le.trans (rpow_le_self_of_one_le x1 (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (major_harmonic x1 _ n ⌈b⌉₊)
    (by positivity : 0 ≤ X^θ))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨p,u⟩ := mem_Icc.mp hq
  have t := tau_ge_one_major p
  have qp : 0 < (q:ℝ) := by exact_mod_cast p
  have h : tau q^b ≤ tau q^⌈b⌉₊ := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le t (Nat.le_ceil b)
  rw [← mul_div_assoc,le_div_iff₀ qp,mul_comm (X^θ)]
  exact mul_le_mul h ((Nat.cast_le.mpr u).trans le) qp.le
    (pow_nonneg (zero_le_one.trans t) _)

lemma major_log_saving (tu : θ < 1/2) (C A : ℝ) :
    ∀ᶠ X : ℝ in atTop, X^θ * log X^C ≤ X/log X^A := by
  have d : 0 < 1-θ := by linarith
  filter_upwards [eventually_gt_atTop 1,
    (isLittleO_log_rpow_rpow_atTop (C+A) d).bound zero_lt_one] with X x h
  have lp := log_pos x
  have xp : 0 < X := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos lp _),
    abs_of_pos (rpow_pos_of_pos xp _),one_mul] at h
  rw [le_div_iff₀ (by positivity : 0 < log X^A),mul_assoc,← rpow_add lp]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ X^θ)).trans_eq ?_
  rw [← rpow_add xp,show θ+(1-θ) = 1 by ring,rpow_one]

theorem major_weight_log (tu : θ < 1/2) (b A : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      (∑ q ∈ moduli X θ, tau q^b * log (2*X)) ≤ X/log X^A := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  obtain ⟨C,_,h⟩ := (l.pow (2^⌈b⌉₊)).mul LogBound.twice
  filter_upwards [h,eventually_ge_atTop 1,major_log_saving tu C A] with X m x1 t
  have xp : 0 < X := by linarith
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (major_weight_sum x1 tu b)
    (log_nonneg (by linarith : 1 ≤ 2*X))).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left m.2 (by positivity : 0 ≤ X^θ)).trans t

/-- Everything on the RHS is explicit. The bound is simultaneous for
    every s and does not depend on the residue, phase, or chosen lift. -/
theorem major_cost_weighted (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P)
    (bp : 0 ≤ b) (ap : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ (log X)^P →
      (∑ q ∈ moduli X θ, tau q^b * majorCost X ((log X)^P) (q*s)) ≤ X/log X^A := by
  have l := (LogBound.const zero_le_one).add ((LogBound.const
    (by positivity : 0 ≤ 8*π)).mul (LogBound.lg.rpow pp))
  obtain ⟨C,cp,h⟩ := l
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    h,major_BV_fixed tp tu pp bp (by positivity : 0 ≤ C+(A+1)),
    major_weight_log tu b (A+1)] with X x lg u m t
  intro s sp su
  have xp : 0 < X := by linarith
  have lp := log_pos x
  unfold majorCost
  simp only [mul_add,mul_left_comm (tau _^b) (1+8*π*log X^P),sum_add_distrib,← mul_sum]
  have v := mul_le_mul_of_nonneg_left (m s sp su) u.1
  refine (add_le_add (v.trans (mul_le_mul_of_nonneg_right u.2 (by positivity))) t).trans ?_
  rw [rpow_add lp, rpow_add_one lp.ne']
  field_simp
  nlinarith

end GoldbachReview
end
