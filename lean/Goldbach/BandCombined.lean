import BandFold

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter
variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

variable {v : ℝ → ℝ}

lemma band_other_cont (hv : Continuous v) (a : ℕ) :
    Continuous (fun t => arcOtherSum q a X η (v t) F B σ) := by
  have g (r : ℕ) : Continuous (fun t => ∑ u ∈ activeSet (slots r) (depth X) X η,
      arcLeftAt q a (primeCutoff_smooth η) X (v t) F B σ r u) := by
    refine continuous_finsetSum _ fun u _ => ?_
    unfold arcLeftAt arcRest arcResponse
    refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => ?_
    exact continuous_finsetSum _ fun z _ =>
      continuous_const.mul ((band_kernel_cont (primeCutoff_smooth η) _ _ z.2).comp hv)
  unfold arcOtherSum arcFold
  exact (((((g 0).const_mul 5).sub ((g 1).const_mul 10)).add
    ((g 2).const_mul 10)).sub ((g 3).const_mul 5)).add (g 4)

lemma band_other_mass_cont (hv : Continuous v) :
    Continuous (bandOther X η F B σ v q) :=
  continuous_finsetSum _ fun _ _ => (band_other_cont hv _).norm.pow _

def bandCombined (X η F B σ : ℝ) (v : ℝ → ℝ) (L R : ℝ) :=
  ∑ j ∈ range (maxSource X F), ∫ t in Set.Icc L R, bandOther X η F B σ v (j+1) t

lemma band_combined (xp : 1 < X) (hv : Continuous v) (η F B σ L R : ℝ) :
    bandCombined X η F B σ v L R ≤ foldCost X ^ 3 *
    ∑ r ∈ range 5, ∑ u ∈ activeSet (slots r) (depth X) X η,
      bandBoxTotal (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
        X F B σ (fun j t => arcKernel (primeCutoff_smooth η) X
          (volumeScale (slots r) (extendIndex u)) j (v t)) L R := by
  let S := fun r => activeSet (slots r) (depth X) X η
  let Z : ∀ (r : ℕ), Indices (slots r) → ∀ q : ℕ, [NeZero q] → ℝ → ℝ := fun r u q _ =>
    bandBoxMass q (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
      X F B σ (fun j t => arcKernel (primeCutoff_smooth η) X
        (volumeScale (slots r) (extendIndex u)) j (v t))
  let μ := volume.restrict (Set.Icc L R)
  have part (j : ℕ) : (∫ t, bandOther X η F B σ v (j+1) t ∂μ) ≤
      foldCost X ^ 3 * ∑ r ∈ range 5, ∑ u ∈ S r, ∫ t, Z r u (j+1) t ∂μ := by
    have m (r : ℕ) (u : Indices (slots r)) (_hu : u ∈ S r) : Integrable (Z r u (j+1)) μ :=
      (band_box_cont (fun j => (band_kernel_cont (primeCutoff_smooth η) _ _ j).comp hv)).integrableOn_Icc
    have w (r : ℕ) (_hr : r ∈ range 5) : Integrable
        (fun t => ∑ u ∈ S r, Z r u (j+1) t) μ := integrable_finsetSum _ (m r)
    refine (integral_mono (μ:=μ) (band_other_mass_cont hv).integrableOn_Icc
      ((integrable_finsetSum _ w).const_mul (foldCost X ^ 3)) (fun t => ?_)).trans_eq ?_
    · simpa only [band_family_mass] using band_other_four (q:=j+1) xp η F B σ v t
    rw [integral_const_mul,integral_finsetSum _ w]
    exact congrArg (fun y => foldCost X ^ 3 * y)
      (sum_congr rfl fun r _ => integral_finsetSum _ (m r))
  refine (sum_le_sum (s:=range (maxSource X F)) fun j _ => part j).trans_eq ?_
  rw [← mul_sum,sum_comm]
  exact congrArg (fun y => foldCost X ^ 3 * y) (sum_congr rfl fun _ _ => sum_comm)

end
end GoldbachReview
