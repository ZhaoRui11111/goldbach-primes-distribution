import OperatorBound
import ArcFourthFixed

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

def ray (q a : ℕ) (b : SourcePoint → ℂ) (j : ℤ) :=
  if _ : NeZero q then ∑ s ∈ arcSources q, arcFactor q a s * b (s,j) else 0

lemma ray_eq (a : ℕ) (b : SourcePoint → ℂ) (j : ℤ) :
    ray q a b j = ∑ s ∈ arcSources q, arcFactor q a s * b (s,j) :=
  dite_eq_left (show NeZero q from inferInstance)

theorem ray_total (x1 : 1 < X) (fp : 1 ≤ F) (j : ℤ) (b : SourcePoint → ℂ) :
    (∑ q ∈ Icc 1 (maxSource X F), ∑ a ∈ Icc 0 q, ‖ray q a b j‖^2) ≤
    12*(1+log X)^2 * ∑ s ∈ fixedSources (maxSource X F), ‖b (s,j)‖^2 := by
  let Q := maxSource X F
  have pq : (Q:ℝ) ≤ X :=
    (le_mul_of_one_le_right (Nat.cast_nonneg Q) fp).trans
      ((from_window x1 fp le_rfl).trans (rpow_le_self_of_one_le x1.le (by norm_num)))
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, 2*∑ s ∈ fixedSources Q with s.1 ∣ q,
        (s.1:ℝ)/q.totient * ‖b (s,j)‖^2 := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨l,u⟩ := mem_Icc.mp hq
      let inst : NeZero q := ⟨Nat.ne_of_gt l⟩
      have m : ((fixedSources Q).filter fun s => s.1 ∣ q) = arcSources q := by
        ext s
        rw [mem_filter,fixedSources_mem,arcSources_mem]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1 l,
          (Nat.le_of_dvd l h.1).trans u⟩,h.2⟩,h.1⟩⟩
      simp_rw [ray_eq,m]
      exact numerators_interval q fun s => b (s,j)
    _ ≤ _ := by
      rw [← mul_sum,show (12:ℝ)*(1+log X)^2 = 2*(6*(1+log X)^2) by ring,
        mul_assoc 2]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simp only [sum_filter]
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun s hs => ?_
      have h := totient_multiples x1.le pq (fixedSources_mem.mp hs).1.1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
      rw [sum_filter,sum_mul]
      simp only [ite_mul,zero_mul,le_refl]

def rayPiece (hw : ContDiff ℝ ∞ w) (X W : ℝ) (i : ℕ) (b : SourcePoint → ℂ)
    (j : ℤ) (x : ℝ) :=
  ∑ p ∈ arcList X, (scaleTile X p i).indicator
    (fun y => ray p.1 p.2 b j * arcKernel hw X W j (arcOffsetX X p y)) x

lemma continuous_kernel (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) :
    Continuous (arcKernel hw X W j) := by
  let s : Source := ⟨1,1⟩
  have h := packet_continuous hw X W {j} (fun _ => 1) s
  have a : sourcePacket hw X W {j} (fun _ => 1) s = arcKernel hw X W j := by
    ext t
    simp only [sourcePacket,sum_singleton,one_mul]
  rw [a] at h
  exact h

lemma rayPiece_measurable (hw : ContDiff ℝ ∞ w) (X W : ℝ) (i : ℕ)
    (b : SourcePoint → ℂ) (j : ℤ) : Measurable (rayPiece hw X W i b j) := by
  refine Finset.measurable_fun_sum _ fun p _ => Measurable.indicator ?_ (tile_measurable _ _ _)
  exact measurable_const.mul ((continuous_kernel hw X W j).measurable.comp
    (show Measurable (arcOffsetX X p) by unfold arcOffsetX; fun_prop))

end
end GoldbachReview
