import BandWeight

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


variable {X W η D r : ℝ} {j : ℤ}

def coordinateCost (D η : ℝ) := 2*(D/η^3)^2

set_option maxRecDepth 3000 in
theorem coordinate_decay :
    ∃ D : ℝ, 0 < D ∧ ∀ {X W η r : ℝ} {j : ℤ},
      0 < X → 0 < W → η*X ≤ 1024*W → W ≤ 3072*X → 0 < η → η ≤ 1 →
      ‖arcKernel (primeCutoff_smooth η) X W j r‖^2 ≤ coordinateCost D η / (1+|r|) := by
  obtain ⟨A,ap,a⟩ := prime_kernel_band
  obtain ⟨C,cp,c⟩ := prime_arc_two
  let D := A+arcLowCost C
  have l : 0 < arcLowCost C := by unfold arcLowCost; positivity
  have dp : 0 < D := by unfold D; positivity
  refine ⟨D,dp,?_⟩
  intro X W η r j xp wp lo up hp hu
  have u : 0 < D/η^3 := by positivity
  rw [le_div_iff₀ (by positivity)]
  rcases le_total |r| 1 with small | large
  · obtain ⟨p⟩ := c X W η xp wp up hp hu
    have m := arcKernel_low (j:=j) (t:=r) (primeCutoff_smooth _) p xp wp.le up
      (_root_.abs_le.mp (small.trans (by norm_num)))
    have k : 1 ≤ heightWeight j := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    have b : arcLowCost (C/η^2) = arcLowCost C / η^2 := by unfold arcLowCost; ring
    rw [b] at m
    have z := (m.trans (div_le_self (by positivity) k)).trans
      (show arcLowCost C / η^2 ≤ D/η^3 by
        exact (div_le_div_of_nonneg_right (by unfold D; linarith : arcLowCost C ≤ D)
          (by positivity : 0 ≤ η^2)).trans
          (div_le_div_of_nonneg_left dp.le (by positivity)
            (pow_le_pow_of_le_one hp.le hu (by decide))))
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) z 2)
      (by linarith : 1+|r| ≤ 2) (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  · have rp := zero_lt_one.trans_le large
    have m := a (j:=j) xp wp lo up hp hu rp le_rfl
    have z := m.trans (show A/η^3/√|r| ≤ D/η^3/√|r| from
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by unfold D; linarith)
        (by positivity)) (by positivity))
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) z 2)
      (by linarith : 1+|r| ≤ 2*|r|) (by positivity) (by positivity)).trans_eq ?_
    rw [div_pow,sq_sqrt rp.le]
    unfold coordinateCost
    field_simp


end
end GoldbachReview
