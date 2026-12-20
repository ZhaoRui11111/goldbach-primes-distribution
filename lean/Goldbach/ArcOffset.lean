import ArcSquares
import ArcTiles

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

variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}

def sourcePacket (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ) (b : SourcePoint → ℂ)
    (s : Source) (t : ℝ) := ∑ j ∈ S, b (s,j) * arcKernel hw X W j t

lemma packet_continuous (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ)
    (b : SourcePoint → ℂ) (s : Source) : Continuous (sourcePacket hw X W S b s) := by
  let c := fun j => b (s,j)
  let H := transportMap (packetTest_smooth hw X W S c) (packetTest_off w X W S c)
  have e : sourcePacket hw X W S b s = (fun t => 𝓕 H (-(W/X)*t)) := by
    ext t
    rw [sourcePacket,kernel_synthesis,← transform_positive]
    rfl
  rw [e]
  exact (𝓕 H).continuous.comp (continuous_const.mul continuous_id)

def sourceSeries (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ)
    (b : SourcePoint → ℂ) (q a : ℕ) [NeZero q] (t : ℝ) :=
  ∑ s ∈ arcSources q, arcFactor q a s * sourcePacket hw X W S b s t

def pointCost (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ)
    (b : SourcePoint → ℂ) (q : ℕ) (t : ℝ) :=
  2*∑ s ∈ arcSources q, (s.1:ℝ)/q.totient * ‖sourcePacket hw X W S b s t‖^2

lemma cost_integrable (hw : ContDiff ℝ ∞ w) (xp : 0 < X) (wp : 0 < W) (S : Finset ℤ)
    (b : SourcePoint → ℂ) (q : ℕ) : Integrable (pointCost hw X W S b q) := by
  exact (integrable_finsetSum _ (fun s _ =>
    (kernel_integrable hw xp wp S (fun j => b (s,j))).const_mul
      ((s.1:ℝ)/q.totient))).const_mul 2

lemma series_integrable (hw : ContDiff ℝ ∞ w) (xp : 0 < X) (wp : 0 < W)
    (S : Finset ℤ) (b : SourcePoint → ℂ) {a : ℕ} (ha : a ∈ Icc 0 q) :
    Integrable (fun t => ‖sourceSeries hw X W S b q a t‖^2) := by
  have h : Continuous (sourceSeries hw X W S b q a) :=
    continuous_finsetSum _ fun s _ => continuous_const.mul (packet_continuous hw X W S b s)
  refine (cost_integrable hw xp wp S b q).mono' ((h.norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (single_le_sum (f:=fun i => ‖sourceSeries hw X W S b q i t‖^2)
    (fun _ _ => sq_nonneg _) ha).trans
      (numerators_interval q (fun s => sourcePacket hw X W S b s t))

theorem offset_bound (hw : ContDiff ℝ ∞ w) (hb : ∀ v, ‖w v‖ ≤ 1)
    (xp : 0 < X) (wp : 0 < W) (S : Finset ℤ) (b : SourcePoint → ℂ) (q : ℕ) [NeZero q] :
    (∑ a ∈ Icc 0 q, ∫ t : ℝ, ‖sourceSeries hw X W S b q a t‖^2) ≤
    2*(X/W * exp 16) * ∑ s ∈ arcSources q, (s.1:ℝ)/q.totient *
      ∑ j ∈ S, ‖b (s,j)‖^2 := by
  rw [← integral_finsetSum _ (fun _ h => series_integrable hw xp wp S b h)]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (cost_integrable hw xp wp S b q) (Eventually.of_forall fun t =>
      numerators_interval q (fun s => sourcePacket hw X W S b s t))).trans ?_
  unfold pointCost sourcePacket
  rw [integral_const_mul,integral_finsetSum _ (fun s _ =>
    (kernel_integrable hw xp wp S (fun j => b (s,j))).const_mul ((s.1:ℝ)/q.totient)),
    mul_assoc,mul_sum (s:=arcSources q) (a:=X/W * exp 16)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
  intro s _
  rw [integral_const_mul,mul_left_comm (X/W * exp 16)]
  exact mul_le_mul_of_nonneg_left (kernel_mass hw hb xp wp S (fun j => b (s,j))) (by positivity)

end
end GoldbachReview
