import BandCombined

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

def bandTotalCost (X T : ℝ) := foldCost X ^ 4 * bandLayerCost X T

lemma band_combined_bound {T Y : ℝ} {v : ℝ → ℝ}
    (xp : 1 < X) (hv : Continuous v) (yp : 0 ≤ Y) (hp : 0 ≤ H)
    (ht : ∀ q : ℕ, q ≤ maxSource X F → (q.divisors.card:ℝ) ≤ T)
    (h : ∀ r : ℕ, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X η,
      Y * arcRestTotal (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
        X F B σ (fun j t => arcKernel (primeCutoff_smooth η) X
          (volumeScale (slots r) (extendIndex u)) j (v t))
        (volume.restrict (Set.Icc L R)) ≤ H) :
    Y * bandCombined X η F B σ v L R ≤ bandTotalCost X T * H := by
  have tp := (Nat.cast_nonneg _).trans (ht 0 (Nat.zero_le _))
  have cp := bandLayerCost_nonneg tp X
  have dp := foldCost_nonneg X
  refine (mul_le_mul_of_nonneg_left (band_combined xp hv η F B σ L R) yp).trans ?_
  rw [mul_left_comm Y,bandTotalCost,pow_succ _ 3,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg dp 3)
  rw [mul_sum]
  let A := (8*(1+log X))^10
  have ap : 0 ≤ A := by unfold A; positivity
  refine (sum_le_sum (g:=fun _ => A*(bandLayerCost X T*H)) ?_).trans ?_
  · intro r hr
    rw [mul_sum]
    have b := mem_range.mp hr
    refine (sum_le_sum (g:=fun _ => bandLayerCost X T*H) ?_).trans ?_
    · intro u hu
      refine (mul_le_mul_of_nonneg_left (band_box_all xp (slots_small b) ht
        (fun j => (band_kernel_cont (primeCutoff_smooth η) _ _ j).comp hv) L R) yp).trans ?_
      rw [mul_left_comm Y]
      exact mul_le_mul_of_nonneg_left (h r b u hu) cp
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (active_count_log (slots_small b) xp η) (mul_nonneg cp hp)
  · rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (5:ℝ) ≤ 1024) ap) (mul_nonneg cp hp)

end
end GoldbachReview
