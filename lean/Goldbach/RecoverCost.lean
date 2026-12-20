import RecoverBudget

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


open scoped ArithmeticFunction.vonMangoldt
variable {X A b θ P B D : ℝ} {N q a R n : ℕ} {I : Set ℝ}

def recoverCost (X D : ℝ) (N q : ℕ) := mainArcScale N q * (6*X/log X^D)

lemma recover_cost_pos (xp : 0 < X) (lp : 0 < log X) (D : ℝ) (N q : ℕ) :
    0 ≤ recoverCost X D N q :=
  mul_nonneg (mainArcScale_nonneg _ _) (by positivity)

theorem recover_cost (x1 : 1 < X) (lg : 1 ≤ log (2*X))
    (hp : 0 < N) (hq : 0 < q) (rp : 1 ≤ R)
    (sp : recoverLoss X * √X ≤ 1/(q:ℝ) * (X/log X^D))
    (sm : recoverLoss X * log X^D ≤ √(R:ℝ)) :
    8 * √X * log (2*X)^3 + log (2*X)^2 * (100 * (X / q / √(R:ℝ) + 1)) +
      mainArcScale N q * (100*X/√(R:ℝ)) ≤ recoverCost X D N q := by
  have xp : 0 < X := by linarith
  have lp := log_pos x1
  have l2 : 0 < log (2*X) := by linarith
  have r : 0 < (R:ℝ) := by exact_mod_cast rp
  have t := recover_scale hp hq
  have z := mainArcScale_nonneg N q
  obtain ⟨g,h⟩ := recover_loss_bounds x1.le lg
  have a := (g.trans sp).trans (mul_le_mul_of_nonneg_right t (by positivity))
  have b : 100*(log (2*X)^2 + 1) * (X/√(R:ℝ)) ≤ X/log X^D := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have u := (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ log X^D)).trans sm
    exact (show _ = X * (100*(log (2*X)^2+1)*log X^D) by ring).le.trans
      (mul_le_mul_of_nonneg_left u xp.le)
  have c := mul_le_mul_of_nonneg_left b z
  have d := mul_le_mul_of_nonneg_right t
    (by positivity : 0 ≤ 100*log (2*X)^2*(X/√(R:ℝ)))
  rw [show 1/(q:ℝ) * (100*log (2*X)^2*(X/√(R:ℝ))) =
      log (2*X)^2 * (100 * (X / q / √(R:ℝ))) by ring] at d
  unfold recoverCost
  have f := mul_nonneg z (by positivity : 0 ≤ X/log X^D)
  linear_combination a + c + d + 4*f

lemma recover_row_cost (x1 : 1 < X) (lg : 1 ≤ log X) (th : θ < 1/2)
    (D : ℝ) (hd : (mainArcExponent b:ℝ) + A ≤ D) (N : ℕ) :
    rowError X θ b (recoverCost X D) N ≤ mainArcRowWeight b N * (X/log X^A) := by
  have xp : 0 < X := by linarith
  have lp := log_pos x1
  have h := mainArcH_nonneg N
  have loss := mainArcLoss_pos b
  have hu : log X^(mainArcExponent b) * log X^A ≤ log X^D := by
    rw [← rpow_natCast,← rpow_add lp]
    exact rpow_le_rpow_of_exponent_le lg hd
  calc
    _ = (∑ q ∈ moduli X θ, tau q^b * ((q:ℝ)/(q.totient:ℝ)^2)) *
        (mainArcH N * (6*X/log X^D)) := by
      rw [rowError,sum_mul]
      exact sum_congr rfl fun q _ => by unfold tau recoverCost mainArcScale; ring
    _ ≤ (mainArcLoss b * log X^(mainArcExponent b)) * (mainArcH N *
        (6*X/(log X^(mainArcExponent b) * log X^A))) :=
      mul_le_mul (mainArcModulus_sum x1.le lg th b)
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hu) h)
        (by positivity) (by positivity)
    _ = (6 * mainArcLoss b * mainArcH N) * (X/log X^A) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end
end GoldbachReview
