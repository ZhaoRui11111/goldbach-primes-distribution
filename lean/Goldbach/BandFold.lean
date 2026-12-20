import BandAll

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

lemma band_fold_four (xp : 1 < X) (η : ℝ) (g : BoxFunc) :
    ‖arcFold X η g‖^4 ≤ foldCost X ^ 3 *
      ∑ r ∈ range 5, ∑ u ∈ activeSet (slots r) (depth X) X η, ‖g r u‖^4 := by
  let G := ∑ r ∈ range 5, ∑ u ∈ activeSet (slots r) (depth X) X η, ‖g r u‖^4
  let D := (8*(1+log X))^10
  have dp : 0 ≤ D := by unfold D; positivity
  have gp : 0 ≤ G := by unfold G; positivity
  have v (r : ℕ) (hr : r < 5) :
      ‖∑ u ∈ activeSet (slots r) (depth X) X η, g r u‖^2 ≤ √(D^3*G) := by
    apply le_sqrt_of_sq_le
    rw [← pow_mul]
    refine (fourth_sum _ _).trans (mul_le_mul
      (pow_le_pow_left₀ (by positivity) (active_count_log (slots_small hr) xp η) 3) ?_
      (by positivity) (by positivity))
    exact single_le_sum (f:=fun k => ∑ u ∈ activeSet (slots k) (depth X) X η, ‖g k u‖^4)
      (fun _ _ => by positivity) (mem_range.mpr hr)
  have t : ‖arcFold X η g‖^2 ≤ 1024*√(D^3*G) :=
    five_norm_sq _ _ _ _ _ _ (by positivity) (v 0 (by decide)) (v 1 (by decide))
      (v 2 (by decide)) (v 3 (by decide)) (v 4 (by decide))
  rw [show 4=2*2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) t 2).trans ?_
  rw [mul_pow,sq_sqrt (by positivity),foldCost,mul_pow 1024 _ 3]
  rw [mul_assoc (1024^3:ℝ)]
  exact mul_le_mul_of_nonneg_right (by norm_num : (1024:ℝ)^2 ≤ 1024^3) (show 0 ≤ D^3*G by positivity)

def bandFamily (X η F B σ : ℝ) (v : ℝ → ℝ) (r : ℕ) (u : Indices (slots r))
    (q : ℕ) [NeZero q] (t : ℝ) :=
  ∑ x : ZMod q, ‖arcLeftAt q x.val (primeCutoff_smooth η) X (v t) F B σ r u‖^4

def bandOther (X η F B σ : ℝ) (v : ℝ → ℝ) (q : ℕ) [NeZero q] (t : ℝ) :=
  ∑ x : ZMod q, ‖arcOtherSum q x.val X η (v t) F B σ‖^4

lemma band_other_four (xp : 1 < X) (η F B σ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    bandOther X η F B σ v q t ≤ foldCost X ^ 3 *
      ∑ r ∈ range 5, ∑ u ∈ activeSet (slots r) (depth X) X η, bandFamily X η F B σ v r u q t := by
  refine (sum_le_sum (s:=univ) fun x _ =>
    band_fold_four xp η (arcLeftAt q (x:ZMod q).val (primeCutoff_smooth η) X (v t) F B σ)).trans_eq ?_
  rw [← mul_sum,sum_comm]
  refine congrArg (fun z => foldCost X ^ 3 * z) (sum_congr rfl fun r _ => ?_)
  exact sum_comm

lemma band_family_mass (X η F B σ : ℝ) (v : ℝ → ℝ) (r : ℕ) (u : Indices (slots r)) :
  bandFamily X η F B σ v r u q = bandBoxMass q (slots r) (extendIndex u)
    (ingredients (muCut X) r) standardCutoff_smooth X F B σ
    (fun j t => arcKernel (primeCutoff_smooth η) X (volumeScale (slots r) (extendIndex u)) j (v t)) := by
  funext t
  simp only [bandFamily,arcLeftAt,bandBoxMass,arcRest,arcResponse]

end
end GoldbachReview
