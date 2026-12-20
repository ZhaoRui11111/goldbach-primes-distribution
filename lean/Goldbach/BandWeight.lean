import BandPhase

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.ExponentialSums (vanDerCorput_integral_second_deriv)
variable {η X W F α r D B : ℝ} {j : ℤ} {w a d : ℝ → ℂ}

lemma band_weighted (j : ℤ) (fp : 0 < F) (hp : 0 < η) (hu : η ≤ 1)
    (lo : F*η ≤ 1024*|α|) (p : Weight a d) (z : Vanish a)
    (db : ∀ x ∈ compactRange, ‖d x‖ ≤ B) :
    ‖arcOsc a (bandWave j α)‖ ≤ 4*B*(bandFactor/η)/√F := by
  let V (y : ℝ) := ∫ x in (1/2:ℝ)..y, bandWave j α x
  have c := band_cont j α
  have dv : ∀ y ∈ compactRange, HasDerivAt V (bandWave j α y) y := by
    intro y _
    exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have ib := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1/2:ℝ)) (b:=4)
    (u:=a) (u':=d) (v:=V) (v':=bandWave j α)
    (by rw [compact_eq]; exact p.slope) (by rwa [compact_eq])
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) p.cont) (c.intervalIntegrable _ _)
  rw [arcOsc,ib,z.left,z.right,zero_mul,zero_mul,sub_zero,zero_sub,norm_neg]
  have m := (norm_nonneg _).trans (db 4 (by constructor <;> norm_num))
  have rem := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/2:ℝ)) (b:=4)
    (f := fun x => d x * V x) (C:=B*((bandFactor/η)/√F)) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at hx
      have hx' : x ∈ compactRange := ⟨hx.1.le,hx.2⟩
      exact arc_mul_bound (db x hx') (band_prefix j fp hp hu lo hx'))
  refine rem.trans ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<4-1/2)]
  have := bandFactor_pos
  exact (mul_le_mul_of_nonneg_left (by norm_num : (4:ℝ)-1/2 ≤ 4)
    (by positivity : 0 ≤ B*(bandFactor/η/√F))).trans_eq (by ring)

lemma band_rate (xp : 0 < X) (wp : 0 < W) (lw : η*X ≤ 1024*W) (fp : 0 < F) (fr : F ≤ |r|) :
    F*η ≤ 1024*|r*(W/X)| := by
  rw [abs_mul,abs_of_pos (div_pos wp xp)]
  have t := mul_le_mul_of_nonneg_left ((le_div_iff₀ xp).mpr lw) fp.le
  exact t.trans (by
    have := mul_le_mul_of_nonneg_right fr (div_pos wp xp).le
    rw [mul_div_assoc,← mul_assoc,mul_comm F, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by norm_num))

theorem prime_kernel_band :
    ∃ D : ℝ, 0 < D ∧ ∀ {X W η F r : ℝ} {j : ℤ},
      0 < X → 0 < W → η*X ≤ 1024*W → W ≤ 3072*X → 0 < η → η ≤ 1 → 0 < F → F ≤ |r| →
      ‖arcKernel (primeCutoff_smooth η) X W j r‖ ≤ (D/η^3)/√F := by
  obtain ⟨C,cp,h⟩ := prime_arc_two
  have := bandFactor_pos
  refine ⟨4*C*bandFactor,by positivity,?_⟩
  intro X W η F r j xp wp lw wu hp hu fp fr
  obtain ⟨p⟩ := h X W η xp wp wu hp hu
  rw [arcKernel_osc]
  exact (band_weighted j fp hp hu (band_rate xp wp lw fp fr) p.w (arcShift_zero _ _ _)
    (fun x hx => (p.bounds x hx).2.1)).trans_eq (by ring)

end
end GoldbachReview
