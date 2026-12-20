import MainArcKernel

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}


def mainArcLine (X t : ℝ) (N : ℕ) : ℂ :=
  ∫ β : ℝ, mainArcKernel X t N β

theorem mainArcIntegral_tail (hX : 0 < X) (hp : 0 < T) (ht : |t| ≤ T/(2*X)) (N : ℕ) :
    Integrable (mainArcKernel X t N) ∧
    ‖mainArcIntegral X T t N - mainArcLine X t N‖ ≤ 4 * X / T := by
  let R := T/X
  have hR : 0 < R := by unfold R; positivity
  have hu : |t| ≤ R/2 := ht.trans_eq (by unfold R; ring)
  obtain ⟨hr,br⟩ := mainArcKernel_side X N hR hu id continuous_id (fun _ => rfl)
  obtain ⟨hl,bl⟩ := mainArcKernel_side X N hR hu (fun x => -x)
    continuous_id'.neg (fun x => abs_neg x)
  have h₁ : IntegrableOn (mainArcKernel X t N) (Set.Iic (-R)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,Set.neg_preimage,Set.neg_Iic,neg_neg]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hl
  have h₂ : IntegrableOn (mainArcKernel X t N) (Set.Iic R) := by
    refine IntegrableOn.mono_set (h₁.union ?_) Set.Iic_subset_Iic_union_Ioc
    exact ((mainArcKernel_continuous X t N).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h₃ : IntegrableOn (mainArcKernel X t N) (Set.Ioi R) := hr
  constructor
  · rw [← integrableOn_univ,← Set.Iic_union_Ioi (a:=R)]
    exact h₂.union h₃
  · rw [integral_comp_neg_Ioi R (mainArcKernel X t N)] at bl
    rw [norm_sub_rev,mainArcLine,mainArcIntegral,← intervalIntegral.integral_Iic_add_Ioi h₂ h₃,
      ← intervalIntegral.integral_Iic_sub_Iic h₁ h₂]
    rw [show ∀ a b c : ℂ, a+b-(a-c) = c+b from fun _ _ _ => by ring]
    refine (norm_add_le _ _).trans ((add_le_add bl br).trans_eq ?_)
    unfold R
    field_simp
    ring

theorem mainArcFinite_bound (hN : 0 < N) (q : ℕ) (T : ℝ) :
    ‖mainArcFinite N q T‖ ≤ (q:ℝ)/(q.totient:ℝ)^2 * mainArcH N := by
  rw [mainArcFinite_eq,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ ((mainArcRankin_sum hN).sum_le_tsum (Icc 1 ⌊T⌋₊)
    (fun l _ => mainArcRankin_nonneg N l))
  exact norm_sum_le_of_le _ fun l hl => (mainArcCoeff_norm N q l).trans
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr
      (by exact_mod_cast (mem_Icc.mp hl).1)))

end GoldbachReview
end
