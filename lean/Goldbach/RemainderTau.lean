import ShiftLossLog

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open MeasureTheory

open Filter



open LixiangAnalyticNumberTheory.ExponentialSums

variable {ε r : ℝ}

/-- Uniform divisor bound, also for the X^40 Fourier cutoff. -/
theorem tau_polynomial (ep : 0 < ε) (rp : 0 < r) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, (q:ℝ) ≤ X^r → (q.divisors.card:ℝ) ≤ X^ε := by
  obtain ⟨C,cp,h⟩ := card_divisors_le_rpow (by positivity : 0 < (ε/2)/r)
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop (by positivity : 0 < ε/2)).eventually
    (eventually_ge_atTop C)] with X xp l
  have p := zero_lt_one.trans xp
  intro q u
  by_cases b : q = 0
  · subst q
    simpa using (show 0 ≤ X^ε by positivity)
  refine (h q (Nat.one_le_iff_ne_zero.mpr b)).trans ?_
  refine (mul_le_mul l (rpow_le_rpow (Nat.cast_nonneg _) u (by positivity : 0 ≤ (ε/2)/r))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← rpow_mul p.le,mul_div_cancel₀ _ rp.ne',← rpow_add p,add_halves]

lemma shift_log_absorb (C : ℝ) (ep : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, log X^C ≤ X^ε := by
  filter_upwards [eventually_gt_atTop 1,
    (isLittleO_log_rpow_rpow_atTop C ep).bound zero_lt_one] with X xp b
  have x := zero_lt_one.trans xp
  have l := log_pos xp
  rwa [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < log X^C),
    abs_of_pos (by positivity : 0 < X^ε)] at b


end
end GoldbachReview
