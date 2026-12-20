import FractionPower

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

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ V U L M : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}


lemma boxLoss_pos (x : 1 < X) (B : ℝ) : 0 ≤ boxLoss X B := by
  have t := sieveConst_pos
  have h := meanLoss_nonneg x
  have p := log_pos x
  unfold boxLoss
  positivity

def groupCost (X B : ℝ) :=
  sieveConst*(2048+8*log X^B) + (65537+4*log X^B+576*boxLoss X B*log X^B*log (2*X))

lemma groupCost_pos (x : 1 < X) (B : ℝ) : 0 ≤ groupCost X B := by
  have t := sieveConst_pos
  have e := boxLoss_pos x B
  have l := log_pos x
  have g := log_nonneg (by linarith : 1 ≤ 2*X)
  unfold groupCost
  positivity

lemma group_cost_le (x : 1 < X) (fp : 1 ≤ F) (dp : 1 ≤ D) (dx : D ≤ X)
    (ju : (J:ℝ) ≤ 2*(F*log X^B)) (up : 1 ≤ U)
    (card : (W.card:ℝ) ≤ boxLoss X B*U) (mp : 1 ≤ M) (n : (N:ℝ) ≤ 2048*M) :
    jointCost N J D W ≤ groupCost X B * (M+partCost (D*F) U) := by
  have sp := sieveConst_pos
  have e := boxLoss_pos x B
  have l := log_pos x
  have g := log_nonneg (by linarith : 1 ≤ 2*X)
  have gd := log_nonneg (by linarith : 1 ≤ 2*D)
  have h := log_le_log (by linarith : 0 < 2*D)
    (show 2*D ≤ 2*X by linarith)
  let c := sieveConst*(2048+8*log X^B)
  let d := 65537+4*log X^B+576*boxLoss X B*log X^B*log (2*X)
  have cp : 0 ≤ c := by unfold c; positivity
  have pp : 0 ≤ d := by unfold d; positivity
  unfold jointCost partCost
  rcases le_total ((D*F)^2) (D*F*U) with b|b
  · rw [min_eq_left b]
    refine (min_le_left _ _).trans ?_
    have v : (2*D)^2*J ≤ 8*log X^B*(D*F)^2 := by
      calc
        _ ≤ (2*D)^2*(2*(F*log X^B)) := mul_le_mul_of_nonneg_left ju (sq_nonneg _)
        _ = (8*log X^B*D^2)*F := by ring
        _ ≤ (8*log X^B*D^2)*F^2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = _ := by ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show c ≤ groupCost X B from le_add_of_nonneg_right pp)
      (show 0 ≤ M+(D*F)^2 by positivity))
    unfold c
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ sp.le
    linarith only [n,v,show 0 ≤ 8*log X^B*M by positivity,sq_nonneg (D*F)]
  rw [min_eq_right b]
  refine (min_le_right _ _).trans ?_
  have hu : F ≤ D*F*U :=
    (le_mul_of_one_le_left (by linarith) dp).trans (le_mul_of_one_le_right (by positivity) up)
  have jl : 2*(J:ℝ) ≤ 4*log X^B*(D*F*U) := by
    linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ log X^B)]
  have t : W.card*(288*D*J*log (2*D)) ≤
      (576*boxLoss X B*log X^B*log (2*X))*(D*F*U) := by
    refine le_trans (b:=boxLoss X B*U * (288*D*(2*(F*log X^B))*log (2*X))) ?_ (by exact le_of_eq (by ring))
    gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show d ≤ groupCost X B from le_add_of_nonneg_left cp)
    (show 0 ≤ M+D*F*U by positivity))
  unfold sparseCost d
  linarith only [t,jl,n,mp,show 0 ≤ log X^B*M by positivity,
    show 0 ≤ D*F*U by positivity,show 0 ≤ boxLoss X B*log X^B*log (2*X)*M by positivity]

lemma omit_bound (xp : 1 ≤ X) (sp : 0 < σ) (act : Active s k X η)
    (ok : qualifies s k v (D*F) X σ) {i : ℕ} (hi : i ∈ s) :
    v i^2 * volumeScale (s.erase i) k * partCost (D*F) (quota X s v) *
      quota X s v ^ (1/32:ℝ) ≤ 3072 * X^2 := by
  have p := zero_le_one.trans (volume_one s k)
  have t : X^(1-σ) ≤ X := by
    simpa using rpow_le_rpow_of_exponent_le xp (show 1-σ ≤ 1 by linarith)
  refine le_trans (le_of_eq ?_) (mul_le_mul ((ok i hi).trans t) (le_refl (volumeScale s k))
    p (zero_le_one.trans xp) |>.trans ((mul_le_mul_of_nonneg_left act.2 (zero_le_one.trans xp)).trans_eq
      (by ring)))
  have np : 0 < lengths k i := by unfold lengths; positivity
  rw [show volumeScale s k = lengths k i * volumeScale (s.erase i) k from
    (mul_prod_erase _ _ hi).symm]
  field_simp

end
end GoldbachReview
