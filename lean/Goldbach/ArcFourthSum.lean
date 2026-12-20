import ArcFourthPartial

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Filter
variable {J : ℕ} {X A : ℝ} {h : ℤ → ℝ → ℂ}

/-- Absolute summation of the high-frequency tail preserves a square gain in the cutoff. -/
theorem arc_tail_abs (jp : 1 ≤ J) (xp : 0 < X) (ap : 0 ≤ A)
    (hs : ∀ x ∈ Set.Ioc (0:ℝ) 1, Summable (fun j : ArcOutside J => h j x))
    (hi : ∀ j : ℤ, j ∉ Icc (-(J:ℤ)) (J:ℤ) →
      IntegrableOn (fun x => ‖h j x‖^2) (Set.Ioc (0:ℝ) 1))
    (hb : ∀ j : ℤ, j ∉ Icc (-(J:ℤ)) (J:ℤ) →
      X * (∫ x in Set.Ioc (0:ℝ) 1, ‖h j x‖^2) ≤ A/(j:ℝ)^4) :
    IntegrableOn (fun x => (∑' j : ArcOutside J, ‖h j x‖)^2) (Set.Ioc (0:ℝ) 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, (∑' j : ArcOutside J, ‖h j x‖)^2) ≤ 4*A/(J:ℝ)^2 := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have tend : ∀ᵐ x ∂μ, Tendsto (fun S : Finset (ArcOutside J) => arcTailPart h S x) atTop
      (nhds ((∑' j : ArcOutside J, ‖h j x‖)^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have a : Tendsto (fun S : Finset (ArcOutside J) => ∑ j ∈ S, ‖h j x‖) atTop
        (nhds (∑' j : ArcOutside J, ‖h j x‖)) := (hs x hx).norm.hasSum
    exact a.pow 2
  have partialBound := arc_tail_part (h:=h) (μ:=μ) jp xp ap
    (fun j => hi j j.property) (fun j => hb j j.property)
  obtain ⟨i,b⟩ := arc_fatou (f:=fun S => arcTailPart h S) (μ:=μ)
    (H:=fun x => (∑' j : ArcOutside J, ‖h j x‖)^2)
    (show 0 ≤ 4*A/(J:ℝ)^2/X by positivity)
    (fun S x => sq_nonneg _) (fun x => sq_nonneg _) (fun S => (partialBound S).1)
    (fun S => (le_div_iff₀ xp).mpr (by rw [mul_comm]; exact (partialBound S).2)) tend
  refine ⟨i, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ xp).mp b

theorem arc_tail_sum (jp : 1 ≤ J) (xp : 0 < X) (ap : 0 ≤ A)
    (hs : ∀ x ∈ Set.Ioc (0:ℝ) 1, Summable (fun j : ArcOutside J => h j x))
    (hi : ∀ j : ℤ, j ∉ Icc (-(J:ℤ)) (J:ℤ) →
      IntegrableOn (fun x => ‖h j x‖^2) (Set.Ioc (0:ℝ) 1))
    (hb : ∀ j : ℤ, j ∉ Icc (-(J:ℤ)) (J:ℤ) →
      X * (∫ x in Set.Ioc (0:ℝ) 1, ‖h j x‖^2) ≤ A/(j:ℝ)^4) :
    ∃ H : ℝ → ℝ, IntegrableOn H (Set.Ioc (0:ℝ) 1) ∧
    (∀ x ∈ Set.Ioc (0:ℝ) 1, ‖∑' j : ArcOutside J, h j x‖^2 ≤ H x) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, H x) ≤ 4*A/(J:ℝ)^2 := by
  obtain ⟨i,b⟩ := arc_tail_abs jp xp ap hs hi hb
  refine ⟨_,i,fun x hx => ?_,b⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm (hs x hx).norm) _

end
end GoldbachReview
