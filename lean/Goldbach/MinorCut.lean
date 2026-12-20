import MinorFar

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


variable {X G B σ ρ ε θ : ℝ} {U : ℝ → ℝ}

lemma spectrum_cut (xp : 2 ≤ X) (th : θ ≤ 1/2)
    (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) (nn : ∀ x, 0 ≤ U x)
    {L M : ℝ} (dc : minorEnergy X θ U 0 ≤ L)
    (mid : ∀ S : Finset ℤ, (∀ k ∈ S, k ≠ 0 ∧ (k.natAbs:ℝ) ≤ X^(40:ℕ)) →
      ∑ k ∈ S, minorEnergy X θ U k ≤ M)
    (far : FarDecay X U) (T t : ℝ) :
    minorForm X θ T t U U ≤ L + M + 4 * X^(-18:ℝ) := by
  have x : 0 < X := by linarith
  refine minor_energy_cap x θ T t um p h nn fun S => ?_
  let A := S.filter (fun k => (k.natAbs:ℝ) ≤ X^(40:ℕ))
  rw [← sum_filter_add_sum_filter_not S (fun k => (k.natAbs:ℝ) ≤ X^(40:ℕ))]
  refine add_le_add ?_ (minor_far xp th far _ (fun k hk => lt_of_not_ge (mem_filter.mp hk).2))
  change ∑ k ∈ A, minorEnergy X θ U k ≤ _
  rw [← sum_filter_add_sum_filter_not A (fun k => k = 0)]
  refine add_le_add ?_ (mid _ (fun k hk =>
    ⟨(mem_filter.mp hk).2,(mem_filter.mp (mem_filter.mp hk).1).2⟩))
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show A.filter (· = 0) ⊆ {0} from fun k hk => mem_singleton.mpr (mem_filter.mp hk).2)
    (fun k _ _ => minor_energy_nn x θ U k)) ?_
  rwa [sum_singleton]


end
end GoldbachReview
