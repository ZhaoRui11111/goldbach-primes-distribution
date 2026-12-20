import MainArcRecovery
import Mathlib.Analysis.Fourier.Convolution

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

open scoped FourierTransform Convolution


def mainArcBox (X t : ℝ) : ℝ → ℂ :=
  (Set.Icc 0 (2*X)).indicator (fun y => e (t*y))

lemma mainArcBox_integrable (X t : ℝ) : Integrable (mainArcBox X t) := by
  rw [mainArcBox,integrable_indicator_iff measurableSet_Icc]
  exact (major_wave_cont t).integrableOn_Icc

def mainArcConvolution (X t : ℝ) : ℝ → ℂ :=
  mainArcBox X t ⋆[ContinuousLinearMap.mul ℂ ℂ] mainArcBox X 0

lemma mainArcConvolution_integrable (X t : ℝ) : Integrable (mainArcConvolution X t) :=
  (mainArcBox_integrable X t).integrable_convolution _ (mainArcBox_integrable X 0)

lemma mainArcConvolution_val (X t x : ℝ) :
    mainArcConvolution X t x =
      ∫ y in Set.Icc (max 0 (x-2*X)) (min x (2*X)), e (t*y) := by
  rw [mainArcConvolution,convolution_def,← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.mul_apply',mainArcBox,Set.indicator,Set.mem_Icc,max_le_iff,le_min_iff,zero_mul]
  have hue : e 0 = 1 := by simp [e]
  rw [hue]
  have h : ((0 ≤ y ∧ x-2*X ≤ y) ∧ y ≤ x ∧ y ≤ 2*X) ↔
      ((0 ≤ y ∧ y ≤ 2*X) ∧ 0 ≤ x-y ∧ x-y ≤ 2*X) := by
    constructor <;> rintro ⟨⟨_,_⟩,_,_⟩ <;> constructor <;> constructor <;> linarith
  simp only [h]
  split_ifs <;> first | solve | simp | tauto

lemma mainArcInterval_empty (a b : ℝ) (f : ℝ → ℂ) :
    (∫ y in Set.Icc a b, f y) = ∫ y in a..max a b, f y := by
  by_cases h : a ≤ b
  · rw [max_eq_right h,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le h]
  · rw [max_eq_left (le_of_not_ge h),Set.Icc_eq_empty h]
    simp

theorem mainArcConvolution_continuous (X t : ℝ) : Continuous (mainArcConvolution X t) := by
  let l := fun x => max 0 (x-2*X)
  let u := fun x => max (l x) (min x (2*X))
  have hl : Continuous l := by unfold l; fun_prop
  have hu : Continuous u := by unfold u; fun_prop
  have hi (a b : ℝ) : IntervalIntegrable (fun y => e (t*y)) volume a b :=
    (major_wave_cont t).intervalIntegrable a b
  have hp := intervalIntegral.continuous_primitive hi 0
  convert (hp.comp hu).sub (hp.comp hl) using 1
  funext x
  rw [mainArcConvolution_val, mainArcInterval_empty]
  exact (intervalIntegral.integral_interval_sub_left (hi 0 (u x)) (hi 0 (l x))).symm

theorem mainArcConvolution_segment (hN : (N:ℝ) ≤ 2*X) (t : ℝ) :
    mainArcConvolution X t N = mainArcSegment N t := by
  rw [mainArcConvolution_val, max_eq_left (sub_nonpos.mpr hN),min_eq_left hN,mainArcSegment,
    intervalIntegral.integral_of_le (Nat.cast_nonneg N),integral_Icc_eq_integral_Ioc]

end GoldbachReview
end
