import TailFourier

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

namespace GoldbachReview

open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open MeasureTheory



variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}


lemma tail_wave (b x y : ℝ) :
    ‖e (b*x)-e (b*y)‖ ≤ 2*π*|b| * |x-y| := by
  have t : ‖majorWave b x - majorWave b y‖ ≤ 2*π*|b| * ‖x-y‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hasDerivAt_e_mul b z).differentiableAt)
      (fun z _ => (major_wave_deriv_norm b z).le) (Set.mem_univ y) (Set.mem_univ x)
  rwa [Real.norm_eq_abs] at t

def tailKernelCost : ℝ := 2*π*(3072*exp 16)

lemma tailKernelCost_pos : 0 < tailKernelCost := by unfold tailKernelCost; positivity

lemma tail_kernel (xp : 0 < X) (wp : 0 < W) (wu : W ≤ 3072*X)
    (hp : 0 < η) (hu : η ≤ 1) (j : ℤ) (x y : ℝ) :
    ‖arcKernel (primeCutoff_smooth η) X W j x - arcKernel (primeCutoff_smooth η) X W j y‖ ≤
      tailKernelCost*|x-y| := by
  let w := primeCutoff η
  let G := fun t u : ℝ => logTest w X W u * e (((-j:ℤ):ℝ)*u) * e (t*(W/X*exp (32*u)))
  have i (t : ℝ) : Integrable (G t) := by
    have c : Continuous (logTest w X W) := (logTest_smooth (primeCutoff_smooth η) X W).continuous
    have l : Continuous (G t) := by unfold G e; fun_prop
    refine l.integrable_of_hasCompactSupport ?_
    exact ((logTest_compact w X W).mul_right (f':=fun u => e (((-j:ℤ):ℝ)*u))).mul_right
      (f':=fun u => e (t*(W/X*exp (32*u))))
  rw [arcKernel_integral,arcKernel_integral,← integral_sub (i x) (i y)]
  let S := Set.Icc (-(1/2:ℝ)) (1/2)
  have c : IntegrableOn (fun _ : ℝ => tailKernelCost*|x-y|) S :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine le_trans (norm_integral_le_of_norm_le
    ((integrable_indicator_iff (show MeasurableSet S from measurableSet_Icc)).mpr c) ?_) ?_
  swap
  · unfold S
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc]
    norm_num
  filter_upwards with u
  by_cases m : u ∈ S
  · have b : W/X * exp (32*u) ≤ 3072*exp 16 :=
      mul_le_mul ((div_le_iff₀ xp).mpr wu) (exp_le_exp.mpr
        (by linarith [show u ≤ 1/2 from m.2])) (by positivity) (by norm_num)
    rw [Set.indicator_of_mem m]
    unfold G
    rw [← mul_sub,norm_mul,norm_mul,norm_e,mul_one]
    have a : ‖logTest w X W u‖ ≤ 1 :=
      norm_logTest (fun t => (primeCutoff_bounds hp hu t).1) X W u
    refine (mul_le_of_le_one_left (norm_nonneg _) a).trans ?_
    rw [mul_comm x,mul_comm y]
    refine (tail_wave _ x y).trans ?_
    rw [abs_of_pos (by positivity : 0 < W/X*exp (32*u))]
    unfold tailKernelCost
    gcongr
  have o : 1/2 ≤ |u| := le_of_not_gt fun p => m (_root_.abs_le.mp p.le)
  simp only [G,logTest_support w X W o,zero_mul,sub_zero,norm_zero,Set.indicator_of_notMem m,
    le_refl]

end
end GoldbachReview
