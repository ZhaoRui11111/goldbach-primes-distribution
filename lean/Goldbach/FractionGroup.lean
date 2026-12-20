import GroupInputs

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


def groupLoss (X B : ℝ) := boxLoss X B +
    8192 * groupCost X B * meanLoss X * (3072^2+3072)

lemma groupLoss_pos (x : 1 < X) (B : ℝ) : 0 ≤ groupLoss X B := by
  have := boxLoss_pos x B
  have := groupCost_pos x B
  have := meanLoss_nonneg x
  unfold groupLoss
  positivity

lemma combine_cost {T V P G E : ℝ} (xp : 0 < X) (gp : 0 ≤ G) (ep : 0 ≤ E)
    (small : V^2*M^2*T ≤ 3072^2*X^2) (other : V^2*M*P*T ≤ 3072*X^2) :
    T*((4*V^2/X^2)*(G*(M+P)*(2048*M*E))) ≤ 8192*G*E*(3072^2+3072) := by
  calc
    _ = 8192*G*E*((V^2*M^2*T+V^2*M*P*T)/X^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by positivity)

theorem group_fraction (r : GroupSetup s k f c X F B η) (sub : W ⊆ fullWindow X F B)
    (vp : ∀ i ∈ s, 0 < v i) (hv : ∀ z ∈ W, inBand s k f c v z)
    (dx : D ≤ X) (src : SourceBox W (windowHeight X F B) D)
    (ok : qualifies s k v (D*F) X σ) (sp : 0 < σ) :
    (∑ z ∈ W, ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) ≤ groupLoss X B := by
  have x : 1 < X := by linarith [r.x]
  have xp : 0 < X := by linarith
  have p := quota_pos xp vp
  let T := quota X s v ^ (1/32:ℝ)
  have tp : 0 ≤ T := by unfold T; positivity
  have m : (∑ z ∈ W, ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) ≤
      T*∑ z ∈ W, ‖sourceCoeff s k f c X z‖^2 := by
    rw [mul_sum]
    exact sum_le_sum fun z hz => fraction_point (norm_nonneg _) p (band_lower xp vp (hv z hz))
  have g := groupCost_pos x B
  have e := meanLoss_nonneg x
  have c₁ := boxLoss_pos x B
  rcases le_total (quota X s v) 1 with lo|up
  · have l : T ≤ 1 := rpow_le_one p.le lo (by norm_num)
    refine m.trans ((mul_le_of_le_one_left (by positivity) l).trans ?_)
    exact ((sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans r.mass).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨i,hi,small⟩ := small_ratio xp r.ne r.hs vp up r.act
  have b := group_subproduct r sub vp hv up dx src (erase_subset i s)
  have mass : (∑ z ∈ W, ‖sourceCoeff s k f c X z‖^2) ≤
      (4*v i^2/X^2)*(∑ z ∈ W, ‖sourceEval (s.erase i) k f c z‖^2) := by
    rw [mul_sum]
    exact sum_le_sum fun z hz => band_upper xp (hv z hz) hi
  have total := mass.trans (mul_le_mul_of_nonneg_left b (by positivity))
  exact (m.trans (mul_le_mul_of_nonneg_left total tp)).trans
    ((combine_cost xp g e small (omit_bound x.le sp r.act ok hi)).trans
      (le_add_of_nonneg_left c₁))

lemma qualifies_mono {h H σ : ℝ} (le : h ≤ H) (hp : 0 ≤ h) (p : 0 < quota X s v)
    (big : qualifies s k v H X σ) : qualifies s k v h X σ := by
  intro i hi
  refine le_trans ?_ (big i hi)
  unfold partCost lengths
  gcongr

end
end GoldbachReview
