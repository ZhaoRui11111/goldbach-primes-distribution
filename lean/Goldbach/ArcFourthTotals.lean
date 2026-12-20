import ArcFourthMultiples

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open Real
variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}


def arcRestAt (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (f : ℕ) [NeZero f] (J : ℕ) (X F σ : ℝ)
    (u : Indices s) (K : ℤ → ℝ → ℂ) (μ : Measure ℝ) :=
  if u ∈ leftKeys s k X (f*F) σ then
    ∑ i ∈ range (maxSource X F / f), arcLayerIntegral s k a hc f (f*(i+1)) J X u K μ
  else 0

def arcRestTotal (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B σ : ℝ) (K : ℤ → ℝ → ℂ) (μ : Measure ℝ) :=
  ∑ n ∈ range (maxSource X F), ∑ u ∈ indexSet s (lastLevel X),
    arcRestAt s k a hc (n+1) (windowHeight X F B) X F σ u K μ

lemma remainderCost_nonneg [NeZero f] (fp : 1 ≤ F) :
    0 ≤ remainderCost s k a hc f J X F σ u := by
  have t := zero_le_one.trans fp
  unfold remainderCost
  dsimp only
  split
  · unfold quota
    positivity
  · exact le_rfl

set_option maxRecDepth 4000 in
theorem BoxOutcome.arc_multiples_bound [NeZero f]
    (r : BoxOutcome f J s k a hc X (f*F) δ θ ν σ A)
    (xp : 1 < X) (fp : 1 ≤ F) (hp : 0 ≤ H)
    (h : u ∈ leftKeys s k X (f*F) σ →
      ArcKernel (sampleLayer f J s k a hc X u) K μ (H/F)) :
    arcRestAt s k a hc f J X F σ u K μ ≤
      arcLoss X H * remainderCost s k a hc f J X F σ u := by
  by_cases e : u ∈ leftKeys s k X (f*F) σ
  · rw [arcRestAt,ite_eq_left e]
    refine arc_multiples xp fp (NeZero.pos f) hp (remainderCost_nonneg fp) ?_
    intro i _
    exact r.arc22 (by linarith) (by linarith) (Nat.dvd_mul_right f (i+1)) e (h e)
  · simp [arcRestAt,remainderCost,e]

/- Sum the individual nonnegative fourth integrals over all remaining layers,
    primitive conductors and all their eligible multiples for one box and F. -/
set_option maxRecDepth 4000 in
theorem BoxSelection.arc_rest {C : ℝ} (b : BoxSelection s k a hc X F B δ θ ν σ A C)
    (xp : 1 < X) (fp : 1 ≤ F) (hp : 0 ≤ H)
    (h : ∀ {f : ℕ} [NeZero f], f ≤ maxSource X F → ∀ u ∈ leftKeys s k X (f*F) σ,
      ArcKernel (sampleLayer f (windowHeight X F B) s k a hc X u) K μ (H/F)) :
    arcRestTotal s k a hc X F B σ K μ ≤
      arcLoss X H * (log X ^ C * X^(-(ν+θ)/2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b.total (arcLoss_nonneg xp hp))
  rw [arcRestTotal,energyCost,mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [mul_sum]
  have m : n+1 ≤ maxSource X F := mem_range.mp hn
  have r := b.sources (from_window xp fp m)
  exact sum_le_sum fun i _ => r.arc_multiples_bound xp fp hp (h m i)

end
end GoldbachReview
