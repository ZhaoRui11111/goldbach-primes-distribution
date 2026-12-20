import KernelSeries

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

variable {X W : ℝ} {w : ℝ → ℂ}

lemma kernel_integrable (hw : ContDiff ℝ ∞ w) (xp : 0 < X) (wp : 0 < W)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    Integrable (fun t => ‖∑ j ∈ s, c j * arcKernel hw X W j t‖^2) := by
  let H := transportMap (packetTest_smooth hw X W s c) (packetTest_off w X W s c)
  have p := (𝓕 H).memLp 2 volume
  have h := (memLp_two_iff_integrable_sq_norm p.aestronglyMeasurable).mp p
  simp_rw [kernel_synthesis,← transform_positive]
  exact h.comp_mul_left' (neg_ne_zero.mpr (div_pos wp xp).ne')

lemma norm_logTest (b : ∀ v, ‖w v‖ ≤ 1) (X W y : ℝ) :
    ‖logTest w X W y‖ ≤ 1 := by
  have t : 0 ≤ logWindow y := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have u : logWindow y ≤ 1 := (mul_le_of_le_one_left (smoothTransition.nonneg _)
    (smoothTransition.le_one _)).trans (smoothTransition.le_one _)
  rw [logTest,norm_mul,Complex.norm_real,Real.norm_of_nonneg t]
  exact (mul_le_of_le_one_left (norm_nonneg _) u).trans (b _)

lemma packet_density (hw : ContDiff ℝ ∞ w) (b : ∀ v, ‖w v‖ ≤ 1) (X W : ℝ)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    (∫ y : ℝ, ‖packetTest w X W s c y‖^2/(32*exp (32*y))) ≤
      exp 16 * ∑ j ∈ s, ‖c j‖^2 := by
  let D := fun y : ℝ => ‖packetTest w X W s c y‖^2/(32*exp (32*y))
  let P := harmonicSum s (fun j => -j) c
  have hd : Continuous D := by
    have h := (packetTest_smooth hw X W s c).continuous
    exact (h.norm.pow 2).div (by fun_prop) (fun _ => by positivity)
  have hp : Continuous P := by unfold P harmonicSum e; fun_prop
  have supp : Function.support D ⊆ Set.Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1) := by
    intro y hy
    have u : |y| < 1/2 := by
      by_contra! h
      apply hy
      unfold D
      rw [packetTest_off w X W s c y h]
      simp
    obtain ⟨i,j⟩ := _root_.abs_lt.mp u
    exact ⟨i,by linarith⟩
  have t := harmonic_parseval s (freq:=fun j => -j) neg_injective c (-(1/2:ℝ))
  rw [← intervalIntegral.integral_eq_integral_of_support_subset supp,← t,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith)
    (hd.intervalIntegrable _ _) ((continuous_const.mul (hp.norm.pow 2)).intervalIntegrable _ _) ?_
  intro y hy
  have l : 1 ≤ exp 16 * (32*exp (32*y)) := by
    rw [mul_left_comm,← exp_add]
    linarith [one_le_exp (show 0 ≤ 16+32*y by linarith [hy.1])]
  change ‖logTest w X W y * P y‖^2 / (32*exp (32*y)) ≤ exp 16 * ‖P y‖^2
  rw [div_le_iff₀ (by positivity),norm_mul,mul_pow,mul_right_comm (exp 16)]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_one₀ (norm_nonneg _) (norm_logTest b _ _ _)).trans l) (by positivity)

/-- Kernel part of (8), with the support scale W/X retained. -/
theorem kernel_mass (hw : ContDiff ℝ ∞ w) (b : ∀ v, ‖w v‖ ≤ 1)
    (xp : 0 < X) (wp : 0 < W) (s : Finset ℤ) (c : ℤ → ℂ) :
    (∫ t : ℝ, ‖∑ j ∈ s, c j * arcKernel hw X W j t‖^2) ≤
      (X/W * exp 16) * ∑ j ∈ s, ‖c j‖^2 := by
  simp_rw [kernel_synthesis]
  rw [offset_parseval (packetTest_smooth hw X W s c) (packetTest_off w X W s c)
    (div_pos wp xp),inv_div,mul_assoc]
  exact mul_le_mul_of_nonneg_left (packet_density hw b _ _ _ _) (by positivity)

end
end GoldbachReview
