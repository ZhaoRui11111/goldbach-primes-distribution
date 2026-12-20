import OffsetPlancherel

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

def arcKernel (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) (t : ℝ) :=
  boxKernel (oscillatingTest_smooth hw t) X W j

lemma arcKernel_integral (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) (t : ℝ) :
    arcKernel hw X W j t =
      ∫ y : ℝ, logTest w X W y * e (((-j:ℤ):ℝ)*y) * e (t*(W/X*exp (32*y))) := by
  change 𝓕 (logTest (oscillatingTest w t) X W) (j:ℝ) = _
  rw [integral_wave]
  apply integral_congr_ae
  filter_upwards with y
  simp only [logTest,oscillatingTest,Int.cast_neg,neg_mul]
  rw [show W/X*exp (32*y) = W*exp (32*y)/X by ring,mul_comm y (j:ℝ)]
  ring

def packetTest (w : ℝ → ℂ) (X W : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) (y : ℝ) :=
  logTest w X W y * harmonicSum s (fun j => -j) c y

lemma packetTest_smooth (hw : ContDiff ℝ ∞ w) (X W : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) :
    ContDiff ℝ ∞ (packetTest w X W s c) := by
  have p (j : ℤ) : ContDiff ℝ ∞ (fun y : ℝ => e (((-j:ℤ):ℝ)*y)) := by
    have l : ContDiff ℝ ∞ (fun y : ℝ => (↑(((-j:ℤ):ℝ)*y):ℂ)) :=
      contDiff_iff_contDiffAt.mpr fun _ => complex_lift (contDiffAt_const.mul contDiffAt_id)
    exact ((contDiff_const.mul l).mul contDiff_const).cexp
  exact (logTest_smooth hw X W).mul (ContDiff.sum fun j _ => contDiff_const.mul (p j))

lemma packetTest_off (w : ℝ → ℂ) (X W : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) :
    halfPeriod (packetTest w X W s c) := by
  intro y hy
  rw [packetTest,logTest_support w X W hy,zero_mul]

theorem kernel_synthesis (hw : ContDiff ℝ ∞ w) (X W : ℝ) (s : Finset ℤ)
    (c : ℤ → ℂ) (t : ℝ) :
    (∑ j ∈ s, c j * arcKernel hw X W j t) =
    ∫ y : ℝ, packetTest w X W s c y * e (t*(W/X*exp (32*y))) := by
  let G := fun j : ℤ => fun y : ℝ => logTest w X W y * e (((-j:ℤ):ℝ)*y) *
    e (t*(W/X*exp (32*y)))
  have b (j : ℤ) : Integrable (G j) := by
    have h : Continuous (logTest w X W) := (logTest_smooth hw X W).continuous
    have l : Continuous (G j) := by unfold G e; fun_prop
    refine l.integrable_of_hasCompactSupport ?_
    exact ((logTest_compact w X W).mul_right (f':=fun y => e (((-j:ℤ):ℝ)*y))).mul_right
      (f':=fun y => e (t*(W/X*exp (32*y))))
  simp_rw [arcKernel_integral hw,← integral_const_mul]
  rw [← integral_finsetSum s (f:=fun j y => c j * G j y)
    (fun j _ => (b j).const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [packetTest,harmonicSum,mul_sum,sum_mul,G]
  exact sum_congr rfl fun j _ => by ring

end
end GoldbachReview
