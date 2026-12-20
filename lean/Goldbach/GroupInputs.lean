import GroupCost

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


structure GroupSetup (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X F B η : ℝ) : Prop where
  x : 8388608 ≤ X
  lg : 1 ≤ log X
  fp : 1 ≤ F
  bp : 0 ≤ B
  ne : s.Nonempty
  hs : s.card ≤ 10
  act : Active s k X η
  factors : Factors 1 s (packets c f k) (lengths k) (1+2*log X)
  mass : (∑ z ∈ fullWindow X F B, ‖sourceCoeff s k f c X z‖^2) ≤ boxLoss X B

def inBand (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (v : ℕ → ℝ) (z : SourcePoint) : Prop :=
  ∀ i ∈ s, v i ≤ ‖(packets c f k i).eval (q:=z.1.1) (Additive.ofMul z.1.2,z.2)‖ ∧
    ‖(packets c f k i).eval (q:=z.1.1) (Additive.ofMul z.1.2,z.2)‖ < 2*v i

lemma band_lower (xp : 0 < X) (vp : ∀ i ∈ s, 0 < v i)
    {z : SourcePoint} (hz : inBand s k f c v z) :
    1 ≤ ‖sourceCoeff s k f c X z‖^2 * quota X s v := by
  have p := prod_pos vp
  have t : (∏ i ∈ s, v i) ≤ ‖sourceEval s k f c z‖ := by
    rw [sourceEval,norm_prod]
    exact prod_le_prod₀ (fun i hi => (vp i hi).le) (fun i hi => (hz i hi).1)
  rw [sourceCoeff_norm xp,div_pow,quota]
  field_simp
  exact pow_le_pow_left₀ p.le t _

lemma band_upper (xp : 0 < X) {z : SourcePoint} (hz : inBand s k f c v z)
    {i : ℕ} (hi : i ∈ s) :
    ‖sourceCoeff s k f c X z‖^2 ≤ (4*v i^2/X^2)*‖sourceEval (s.erase i) k f c z‖^2 := by
  rw [sourceCoeff_norm xp,sourceEval,← mul_prod_erase _ _ hi,norm_mul]
  have h := (hz i hi).2.le
  exact (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) xp.le)
      2).trans_eq (by unfold sourceEval; ring)

lemma group_size (r : GroupSetup s k f c X F B η) (sub : W ⊆ fullWindow X F B)
    (vp : ∀ i ∈ s, 0 < v i) (hv : ∀ z ∈ W, inBand s k f c v z) :
    (W.card:ℝ) ≤ boxLoss X B * quota X s v := by
  have xp : 0 < X := by linarith [r.x]
  have p := quota_pos xp vp
  calc
    _ = ∑ _z ∈ W, (1:ℝ) := by simp
    _ ≤ ∑ z ∈ W, ‖sourceCoeff s k f c X z‖^2 * quota X s v :=
      sum_le_sum fun z hz => band_lower xp vp (hv z hz)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans r.mass) p.le

lemma group_subproduct (r : GroupSetup s k f c X F B η) (sub : W ⊆ fullWindow X F B)
    (vp : ∀ i ∈ s, 0 < v i) (hv : ∀ z ∈ W, inBand s k f c v z)
    (up : 1 ≤ quota X s v) (dx : D ≤ X) (src : SourceBox W (windowHeight X F B) D)
    {t : Finset ℕ} (ts : t ⊆ s) :
    (∑ z ∈ W, ‖sourceEval t k f c z‖^2) ≤
      groupCost X B * (volumeScale t k + partCost (D*F) (quota X s v)) *
        (2048*volumeScale t k*meanLoss X) := by
  have x := r.x
  have xp : 1 < X := by linarith
  have fp := r.fp
  have lg := r.lg
  have jp : 1 ≤ F*log X^B := one_le_mul_of_one_le_of_one_le fp (one_le_rpow lg r.bp)
  have ju : (windowHeight X F B:ℝ) ≤ 2*(F*log X^B) :=
    (Nat.ceil_lt_add_one (zero_le_one.trans jp)).le.trans (by linarith)
  have n := last_scale ((card_le_card ts).trans r.hs) k
  have card := group_size r sub vp hv
  have b := group_cost_le xp fp src.d1 dx ju up card (volume_one t k) n
  have mt : volumeScale t k ≤ volumeScale s k :=
    prod_le_prod_of_subset_of_one_le₀ ts (fun _ _ => by unfold lengths; positivity)
      (fun _ _ _ => one_le_pow₀ (by norm_num))
  have u : (lastIndex t k:ℝ) ≤ X^2 := by
    have := r.act.2
    nlinarith
  have m := divisor_loss_le _ xp ((first_pos t k).trans_le (endpoints t k)) u
  have mp := meanLoss_nonneg xp
  have d := src.d1
  have g := groupCost_pos xp B
  have pos := le_trans zero_le_one (volume_one t k)
  have c₁ : 0 ≤ partCost (D*F) (quota X s v) := by unfold partCost; positivity
  have ml : 0 ≤ divisorLoss (1+2*log X) (lastIndex t k) := by
    have := log_natCast_nonneg (lastIndex t k)
    unfold divisorLoss
    positivity
  exact (two_sieves src r.factors ts).trans (mul_le_mul b
    (mul_le_mul n m ml (by positivity)) (by positivity) (by positivity))

end
end GoldbachReview
