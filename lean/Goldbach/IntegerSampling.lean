import ActualLayers
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.SieveMethods.DirichletPolynomials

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
open scoped ArithmeticFunction.zeta


def clockPoint (j : ℤ) := -(j:ℝ)*(π/16)
def boundaryPoint (J k : ℕ) : ℝ := ((k:ℝ)-J-1/2)*(π/16)

def sampleEnergy (f d : ℝ → ℂ) (t : ℝ) := ‖f t‖^2+‖d t‖^2

variable {f d : ℝ → ℂ}

lemma sampleEnergy_cont (fc : Continuous f) (dc : Continuous d) :
    Continuous (sampleEnergy f d) :=
  (fc.norm.pow 2).add (dc.norm.pow 2)

lemma local_sample (h : ∀ t, HasDerivAt f (d t) t) (dc : Continuous d) (x : ℝ) :
    ‖f x‖^2 ≤ 8 * ∫ t in (x-π/16/2)..(x+π/16/2), sampleEnergy f d t := by
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have p : 0 < π/16 := by positivity
  have u : (π/16)⁻¹ ≤ 7 := (inv_le_iff_one_le_mul₀ p).mpr (by linarith [pi_gt_three])
  have m := gallagher_sobolev_sq_midpoint (f:=f) (f':=d) (x:=x) p
    (fun t _ => h t) dc.continuousOn
  refine m.trans ?_
  have c₁ : Continuous (fun t => (π/16)⁻¹ * ‖f t‖^2) := (continuous_const (y:=(π/16)⁻¹)).mul (fc.norm.pow 2)
  have c₂ : Continuous (fun t => ‖f t‖ * ‖d t‖) := fc.norm.mul dc.norm
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
    ((c₁.add c₂).intervalIntegrable _ _)
    ((continuous_const.mul (sampleEnergy_cont fc dc)).intervalIntegrable _ _)
  intro t _
  change (π/16)⁻¹*‖f t‖^2 + ‖f t‖*‖d t‖ ≤ 8*(‖f t‖^2+‖d t‖^2)
  nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg ‖f t‖),
    sq_nonneg (‖f t‖-‖d t‖),sq_nonneg ‖d t‖]

lemma clock_reindex (g : ℤ → ℝ) (J : ℕ) :
    (∑ j ∈ Icc (-(J:ℤ)) J, g j) = ∑ k ∈ range (2*J+1), g ((J:ℤ)-k) := by
  symm
  refine sum_bij' (fun k _ => (J:ℤ)-k) (fun j _ => ((J:ℤ)-j).toNat)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
  · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
  · intro k _; omega
  · intro j hj; rw [mem_Icc] at hj; omega

theorem integer_sampling (h : ∀ t, HasDerivAt f (d t) t) (dc : Continuous d)
    {J : ℕ} (hj : 1 ≤ J) :
    (∑ j ∈ Icc (-(J:ℤ)) J, ‖f (clockPoint j)‖^2) ≤
      8 * ∫ t in (-(J:ℝ))..J, sampleEnergy f d t := by
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have ec := sampleEnergy_cont fc dc
  have jt : (1:ℝ) ≤ J := by exact_mod_cast hj
  have pl := pi_pos
  have pu := pi_lt_four
  have c : boundaryPoint J (2*J+1) = ((J:ℝ)+1/2)*(π/16) := by
    unfold boundaryPoint
    push_cast
    ring
  have l : boundaryPoint J 0 = -(((J:ℝ)+1/2)*(π/16)) := by
    unfold boundaryPoint
    push_cast
    ring
  have sub : ((J:ℝ)+1/2)*(π/16) ≤ J := by nlinarith
  have pos : 0 ≤ ((J:ℝ)+1/2)*(π/16) := by positivity
  rw [clock_reindex]
  calc
    _ ≤ ∑ k ∈ range (2*J+1),
        8 * ∫ t in (boundaryPoint J k)..(boundaryPoint J (k+1)), sampleEnergy f d t := by
      refine sum_le_sum fun k _ => ?_
      have a := local_sample h dc (clockPoint ((J:ℤ)-k))
      have u : clockPoint ((J:ℤ)-k)-π/16/2 = boundaryPoint J k := by
        unfold clockPoint boundaryPoint; push_cast; ring
      have v : clockPoint ((J:ℤ)-k)+π/16/2 = boundaryPoint J (k+1) := by
        unfold clockPoint boundaryPoint; push_cast; ring
      rwa [u,v] at a
    _ ≤ _ := by
      rw [← mul_sum,intervalIntegral.sum_integral_adjacent_intervals
        (a:=boundaryPoint J) (n:=2*J+1) (f:=sampleEnergy f d)
        (fun _ _ => ec.intervalIntegrable _ _),c,l]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval (by linarith) (by linarith) sub
          (Filter.Eventually.of_forall fun t => add_nonneg (sq_nonneg _) (sq_nonneg _))
          (ec.intervalIntegrable _ _)) (by norm_num)

end
end GoldbachReview
