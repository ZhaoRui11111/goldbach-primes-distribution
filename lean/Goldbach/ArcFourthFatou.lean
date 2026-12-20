import ArcFourthReciprocal

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Filter
lemma arc_fatou {ι:Type*} [Countable ι] {μ:Measure ℝ} {f:Finset ι → ℝ → ℝ} {H:ℝ→ℝ} {C:ℝ}
    (cp:0≤C) (fp: ∀ S x, 0 ≤ f S x) (hp:∀ x,0≤H x)
    (fi:∀ S,Integrable (f S) μ) (b:∀ S, (∫ x, f S x ∂μ) ≤ C)
    (l:∀ᵐ x ∂μ, Tendsto (fun S => f S x) atTop (nhds (H x))) :
    Integrable H μ ∧ (∫ x, H x ∂μ) ≤ C := by
  have m : AEStronglyMeasurable H μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun S => (fi S).1) l
  have p : 0 ≤ᵐ[μ] H := Eventually.of_forall hp
  have e : (∫⁻ x, ENNReal.ofReal (H x) ∂μ) ≤ ENNReal.ofReal C := by
    let g := fun S x => ENNReal.ofReal (f S x)
    have gm : ∀ S, AEMeasurable (g S) μ := fun S => (fi S).aemeasurable.ennreal_ofReal
    have eq : (fun x => ENNReal.ofReal (H x)) =ᵐ[μ] (fun x => liminf (fun S => g S x) atTop) := by
      filter_upwards [l] with x hx
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
    refine (lintegral_congr_ae eq).trans_le ((lintegral_liminf_le' (u:=atTop) gm).trans ?_)
    refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun S => ?_))
    rw [show (∫⁻ x, g S x ∂μ) = ENNReal.ofReal (∫ x, f S x ∂μ) from
      (ofReal_integral_eq_lintegral_ofReal (fi S) (Eventually.of_forall (fp S))).symm]
    exact ENNReal.ofReal_le_ofReal (b S)
  have i : Integrable H μ :=
    ⟨m,(hasFiniteIntegral_iff_ofReal p).mpr (lt_of_le_of_lt e ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i p] at e
  exact ⟨i,(ENNReal.ofReal_le_ofReal_iff cp).mp e⟩

end
end GoldbachReview
