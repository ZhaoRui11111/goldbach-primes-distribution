import ArcFourthRestrict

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


variable {P : ℤ → ℝ → ℂ} {D C : ℝ}

lemma arc_mellin_rescale (D : ℝ) (fp : 0 < F) :
    arcMellinCost (D/√F) = arcMellinCost D/F/F := by
  have p := sqrt_pos.mpr fp
  unfold arcMellinCost
  field_simp
  ring_nf
  rw [show (√F)^4 = F^2 by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt fp.le]]

lemma arc_loss_rescale (X D T : ℝ) (fp : 0 < F) :
    F * (arcLoss X (D/F) * T) = arcLoss X D * T := by
  unfold arcLoss
  field_simp

theorem BoxSelection.arc_segment (b : BoxSelection s k a hc X F B δ θ ν σ A C)
    (xp : 1 < X) (fp : 1 ≤ F)
    (p : ∀ j : ℤ, Smooth3 (P j) (D/√F))
    (u : ∀ j : ℤ, Set.EqOn (K j) (arcRemod P j) (Set.Icc 1 2)) :
    F * arcRestTotal s k a hc X F B σ K (volume.restrict (Set.Icc 1 2)) ≤
      arcLoss X (arcMellinCost D) * (log X ^ C * X^(-(ν+θ)/2)) := by
  have f₁ : 0 < F := by linarith
  have sub : Set.Icc (1:ℝ) 2 ⊆ Set.Ioc (1/2:ℝ) 4 := by
    intro t h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have cont (j : ℤ) : ContinuousOn (arcRemod P j) compactRange :=
    (p j).w.continuous.mul ((tone_continuous _ _).mono fun _ h => range_pos h)
  have hp : 0 ≤ arcMellinCost D/F := by
    unfold arcMellinCost
    rw [mul_assoc 8,← sq]
    positivity
  rw [← arc_loss_rescale _ _ _ f₁]
  refine mul_le_mul_of_nonneg_left ?_ f₁.le
  refine (arc_total_mono sub Set.Ioc_subset_Icc_self cont u measurableSet_Icc).trans ?_
  apply b.arc_rest xp fp hp
  intro f inst _ i _
  rw [← arc_mellin_rescale _ f₁]
  exact arc_mellin fun z _ => p z.2

end
end GoldbachReview
