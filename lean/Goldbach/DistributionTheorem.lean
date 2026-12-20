import FullDistribution
import FejerWindow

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

/-- Fejér approximation, including the empty interval and arbitrary real endpoints. -/
theorem window_recovery : WindowRecovery := by
  intro X R N I xp rp nx ord sub
  exact fejer_window xp rp nx ord sub

/-- Weighted mean square distribution of ordered pairs of primes.
    The exponent is fixed before the constants and the asymptotic threshold.
    Both interval choices and the admissible residue class may vary with N and q. -/
theorem improved_distribution : ImprovedGoal := by
  intro θ tp th
  exact distribution_of_windows window_recovery tp th

/-- The original exponent 3/7 follows by specialization. -/
theorem base_distribution : BaseGoal :=
  improved_implies_base improved_distribution

end
end GoldbachReview
