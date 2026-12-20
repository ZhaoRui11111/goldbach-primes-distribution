import HeightMass
import GaussKernelHigh
import GaussFoldIntegral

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
variable {i : ℕ} {j : ℤ} {η D x : ℝ}

def heightBox (hw : ContDiff ℝ ∞ w) (X : ℝ) (i : ℕ) (j : ℤ) (x : ℝ)
    (r : ℕ) (u : Indices (slots r)) :=
  rayPiece hw X (volumeScale (slots r) (extendIndex u)) i
    (sourceCoeff (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff X) j x

theorem ray_integral (hw : ContDiff ℝ ∞ w) (xp : 1 < X) (b : SourcePoint → ℂ) (j : ℤ)
    (hc : ∀ t, |t| ≤ 2*2^i → ‖arcKernel hw X W j t‖ ≤ D)
    (mass : (∑ s ∈ fixedSources (maxSource X (2^i)), ‖b (s,j)‖^2) ≤ fixedLoss X) :
    IntegrableOn (fun y => ‖rayPiece hw X W i b j y‖^2) (Set.Ioc 0 1) ∧
    X * (∫ y in Set.Ioc (0:ℝ) 1, ‖rayPiece hw X W i b j y‖^2) ≤
      D^2 * (4*2^i*(12*(1+log X)^2 * fixedLoss X)) := by
  have x : 0 < X := by linarith
  have fp : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have h := (allCharges_int X (2^i) b j).const_mul (D^2)
  have a : ∀ᵐ y ∂volume.restrict (Set.Ioc (0:ℝ) 1), ‖rayPiece hw X W i b j y‖^2 ≤
      D^2 * allCharges X (2^i) b j y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact ray_major hw xp b j hc ⟨hy.1.le,hy.2⟩
  refine ⟨h.integrableOn.mono' (((rayPiece_measurable hw X W i b j).norm.pow_const 2
    ).aestronglyMeasurable) ?_,?_⟩
  · simpa only [Real.norm_of_nonneg (sq_nonneg _)] using a
  · have g := integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      h.integrableOn a
    have v := setIntegral_le_integral (s:=Set.Ioc (0:ℝ) 1) h
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (allCharges_nn _ _ _ _ _))
    refine (mul_le_mul_of_nonneg_left (g.trans v) x.le).trans ?_
    rw [integral_const_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((allCharges_area xp fp b j).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mass (by positivity))
        (by positivity))) (sq_nonneg _)

def modeFold (hw : ContDiff ℝ ∞ w) (X η : ℝ) (i : ℕ) (j : ℤ) (x : ℝ) :=
  arcFold X η (heightBox hw X i j x)

lemma modeFold_eq (hw : ContDiff ℝ ∞ w) (xp : 1 < X) (η : ℝ) (j : ℤ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) {a : ℕ} (ha : (q,a) ∈ arcList X)
    (t : x ∈ scaleTile X (q,a) i) :
    modeFold hw X η i j x = arcMode q a hw X η (arcOffsetX X (q,a) x) j := by
  have m (r : ℕ) (u : Indices (slots r)) :
      heightBox hw X i j x r u = ∑ s ∈ arcSources q, arcFactor q a s *
        modeCoeff s.2 (oscillatingTest_smooth hw (arcOffsetX X (q,a) x)) X (slots r)
          (extendIndex u) (ingredients (muCut X) r) standardCutoff j := by
    rw [heightBox,ray_value hw xp _ _ _ hx ha t,ray_eq,sum_mul]
    exact sum_congr rfl fun s _ => mul_assoc _ _ _
  simp only [modeFold,arcFold,m,arcMode,combinedMode,kernelColumn,
    mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  have key (r : ℕ) (l : ℂ) :
      l * (∑ u ∈ activeSet (slots r) (depth X) X η, ∑ s ∈ arcSources q, arcFactor q a s *
        modeCoeff s.2 (oscillatingTest_smooth hw (arcOffsetX X (q,a) x)) X (slots r)
          (extendIndex u) (ingredients (muCut X) r) standardCutoff j) =
      ∑ s ∈ arcSources q, arcFactor q a s * (l *
        kernelColumn s.2 (oscillatingTest_smooth hw (arcOffsetX X (q,a) x)) X η standardCutoff r j) := by
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [← mul_sum,kernelColumn,mul_left_comm]
  rw [key,key,key,key]
  simp only [kernelColumn]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

end
end GoldbachReview
