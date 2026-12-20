import RowEstimate

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open MeasureTheory

variable {q d a h j N Q : ℕ} {X T t θ b A G P : ℝ}


/-- Proposition (2) implies the weighted row estimate on the minor arcs.
    The width exponent P and the modulation interval remain unchanged. -/
theorem row_minor_of_minorGoal (th : θ < 1/2)
    (gain : (rowLossExponent b:ℝ) + 2*(A+2) ≤ G)
    (hm : MinorGoal θ G P) : MainArcMinorRowGoal θ A b P := by
  obtain ⟨C,cp,m⟩ := hm
  refine ⟨√(2^(rowLossExponent b) * C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    m] with X x1 lg hx
  intro T t ht
  exact row_minor_estimate cp x1 lg th gain (hx t ht)

/-- Combine the major estimate and the actual minor-arc reduction at the same P. -/
theorem row_full_of_minorGoal (tp : 0 ≤ θ) (th : θ < 1/2) (bp : 0 ≤ b) (ap : 0 ≤ A)
    (power : (mainArcExponent b:ℝ) + (A+2) ≤ P/2)
    (gain : (rowLossExponent b:ℝ) + 2*(A+2) ≤ G)
    (hm : MinorGoal θ G P) : FullRowGoal θ A b P :=
  mainArcFull_of_minor tp th bp ap power (row_minor_of_minorGoal th gain hm)

end GoldbachReview
end
