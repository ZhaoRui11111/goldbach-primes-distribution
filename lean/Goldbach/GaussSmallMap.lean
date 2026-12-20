import GaussFoldIntegral
import OperatorBound
import GaussBudget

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

variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X η F B W x : ℝ} {i : ℕ} {w : ℝ → ℂ}

lemma arcWindow_below (q a : ℕ) [NeZero q] (S : Finset SourcePoint)
    (b : SourcePoint → ℂ) (K : ℤ → ℝ → ℂ) (X ξ : ℝ) :
    arcWindow q a S (belowCut X b) K ξ =
    arcWindow q a (S.filter fun z => ‖b z‖ < 1/X^2) b K ξ := by
  simp only [arcWindow,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases t : ‖b z‖ < (X^2)⁻¹ <;> simp [belowCut,t]

def tinyMap (X η B : ℝ) (i : ℕ) (x : ℝ) : BoxFunc :=
  fun r u => arcOperator (primeCutoff_smooth η) X (volumeScale (slots r) (extendIndex u))
    B i (belowCut X (sourceCoeff (slots r) (extendIndex u)
      (ingredients (muCut X) r) standardCutoff X)) x

lemma tinyMap_tile (xp : 1 < X) (η B : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ha : (q,a) ∈ arcList X) (t : x ∈ scaleTile X (q,a) i) :
    arcFold X η (tinyMap X η B i x) =
      arcTiny q a X η (arcOffsetX X (q,a) x) (2^i) B := by
  have big : (q:ℝ)*2^i ≤ X^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    exact tile_size ha t
  apply arcFold_congr
  intro r _ u _
  unfold tinyMap
  rw [on_tile _ xp.le _ _ _ _ hx ha t,branch_eq_window _ _ _ _ _ _
    (one_le_pow₀ (by norm_num)) big,arcWindow_below]
  rfl

def tinyCost (X η B : ℝ) := 12*(1024/η)*exp 16*(1+log X)^2 * (6*log X^B/X^3)

lemma tinyCost_pos (xp : 1 < X) (hp : 0 < η) (B : ℝ) :
    0 ≤ tinyCost X η B := by
  have p : 0 < X := by linarith
  have h := log_pos xp
  unfold tinyCost
  positivity

lemma operator_effective (xp : 1 < X) (hp : 0 < η) (wp : 0 < W)
    (low : η*X ≤ 1024*W) (B : ℝ) :
    operatorCost X W * (6*log X^B/X^3) ≤ tinyCost X η B := by
  have p : 0 < X := by linarith
  have h := log_pos xp
  have b : X/W ≤ 1024/η := (div_le_div_iff₀ wp hp).mpr (by linarith)
  unfold operatorCost tinyCost
  gcongr

theorem tinyMap_integral (xp : 1 < X) (lg : 1 ≤ log X) (hp : 0 < η) (hu : η ≤ 1)
    (bp : 0 ≤ B) (i : ℕ) :
    IntegrableOn (fun x => ‖arcFold X η (tinyMap X η B i x)‖^2) (Set.Ioc 0 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, ‖arcFold X η (tinyMap X η B i x)‖^2) ≤
      foldCost X ^ 2 * tinyCost X η B := by
  apply arcFold_integral xp η (tinyMap X η B i) _ (tinyCost_pos xp hp B)
  · exact fun _ _ _ _ => arcOperator_measurable _ _ _ _ _ _
  intro r _ u m
  have wp : 0 < volumeScale (slots r) (extendIndex u) :=
    zero_lt_one.trans_le (volume_one _ _)
  have low := (mem_filter.mp m).2.1
  refine ⟨operator_integrable _ xp wp _ _ _,?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact (operator_small (primeCutoff_smooth η) (fun t => (primeCutoff_bounds hp hu t).1)
    xp lg wp bp i _).trans (operator_effective xp hp wp low B)

end
end GoldbachReview
