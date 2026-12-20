import LayerCost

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
open scoped ArithmeticFunction.zeta

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ θ ν δ K : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}


variable {q : ℕ} [NeZero q] {hc : ContDiff ℝ ∞ c.g}


def energyCost (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B σ : ℝ) :=
  ∑ i ∈ range (maxSource X F), ∑ u ∈ indexSet s (lastLevel X),
    remainderCost s k f hc (i+1) (windowHeight X F B) X F σ u

lemma split_window (X F B : ℝ) (g : SourcePoint → ℝ) :
    (∑ i ∈ range (maxSource X F), ∑ z ∈ fullWindow X F B with z.1.1 = i+1, g z) =
      ∑ z ∈ fullWindow X F B, g z := by
  let a := fun z : SourcePoint => z.1.1-1
  have h : ∀ z ∈ fullWindow X F B, a z ∈ range (maxSource X F) := by
    intro z hz
    have t := (conductor_mem.mp hz).1
    unfold a
    exact mem_range.mpr (by omega)
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to h g)
  refine sum_congr rfl fun i _ => sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [mem_filter,a]
  by_cases m : z ∈ fullWindow X F B
  · have p := (conductor_mem.mp m).1.1
    simp only [m,true_and]
    omega
  · simp [m]

theorem total_energyCost (h : AllSources s k f hc X F B δ θ ν σ K)
    (r : GroupSetup s k f c X F B η) :
    energyCost s k f hc X F B σ ≤ boxLoss X B * X^(-(ν+θ)/2) := by
  have x : 1 < X := by linarith [r.x]
  have p : 0 < X := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r.mass (by positivity : 0 ≤ X^(-(ν+θ)/2)))
  rw [← split_window,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have b := from_window (q:=i+1) x r.fp (mem_range.mp hi)
  exact ((h b).conductor_cost p).trans
    (mul_le_mul_of_nonneg_right (mass_slice r.fp b) (by positivity))

end
end GoldbachReview
