import RemainderTau
import BandLocal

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



variable {D₁ D₂ G C ε ρ : ℝ}

lemma shift_depth_log : LogBound (fun X => (depth X:ℝ)+1) := by
  obtain ⟨A,ap,h⟩ := (LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul
    ((LogBound.const zero_le_one).add LogBound.lg)
  refine ⟨A,ap,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with X m xp
  exact ⟨by positivity,(depth_bound xp).trans m.2⟩

lemma arcLoss_log {H : ℝ → ℝ} (h : LogBound H) : LogBound (fun X => arcLoss X (H X)) := by
  have q := LogBound.const (zero_le_one.trans heightCost_one)
  have m := (LogBound.const (by norm_num : (0:ℝ) ≤ 6)).mul
    ((LogBound.const zero_le_one).add LogBound.lg)
  exact ((m.pow 3).mul q).mul (((LogBound.const
    (by positivity : (0:ℝ) ≤ 1024^4)).mul q).mul h)

lemma bandBudget_log (p : 0 < D₁) (q : 0 < D₂) (g : 0 ≤ G) :
    LogBound (fun X => bandBudget X G D₁ D₂ 1) := by
  have r := shift_width_log g
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have h := LogBound.const (by norm_num : (0:ℝ) ≤ 8)
  have y := LogBound.const (by norm_num : (0:ℝ) ≤ 2)
  have f := (LogBound.const (by norm_num : (0:ℝ) ≤ 1024)).mul ((h.mul l).pow 10)
  have b := ((LogBound.const zero_le_one).pow 3).mul
    (((LogBound.const (by norm_num : (0:ℝ) ≤ 300)).mul l).pow 30)
  have v := ((shift_depth_log.mul y).mul ((f.pow 4).mul b))
  have a : LogBound (fun X => D₁/primeWidth X G^2) := by
    simp only [div_eq_mul_inv,← inv_pow]
    exact (LogBound.const p.le).mul (r.pow 2)
  have c : LogBound (fun X => D₂/primeWidth X G^5) := by
    simp only [div_eq_mul_inv,← inv_pow]
    exact (LogBound.const q.le).mul (r.pow 5)
  have u := (LogBound.const (show 0 ≤ (2:ℝ)^69 + 4*(2+arcEdge)^2 by positivity)).mul a
  have z := (h.mul c).mul c
  have w := (LogBound.const (by norm_num : (0:ℝ) ≤ 262144)).mul ((h.mul z).mul z)
  exact v.mul ((arcLoss_log ((LogBound.const
    (by norm_num : (0:ℝ) ≤ 4)).mul (u.pow 4))).add (y.mul (arcLoss_log w)))

lemma band_cost_absorb (p : 0 < D₁) (q : 0 < D₂) (g : 0 ≤ G) (c : 0 ≤ C)
    (ep : 0 < ε) (ρ : ℝ) :
    ∀ᶠ X : ℝ in atTop, bandBudget X G D₁ D₂ (X^(ε/6)) * (log X^C * X^(-ρ)) ≤
      X^(-ρ+ε) := by
  obtain ⟨A,_,h⟩ := (bandBudget_log p q g).mul (LogBound.lg.rpow c)
  filter_upwards [h,shift_log_absorb A (by positivity : 0 < ε/2),eventually_gt_atTop 1]
    with X m k xp
  have a := zero_lt_one.trans xp
  calc
    _ = (bandBudget X G D₁ D₂ 1 * log X^C) * ((X^(ε/6))^3 * X^(-ρ)) := by
      unfold bandBudget bandTotalCost bandLayerCost
      ring
    _ ≤ X^(ε/2) * ((X^(ε/6))^3 * X^(-ρ)) :=
      mul_le_mul_of_nonneg_right (m.2.trans k) (by positivity)
    _ = _ := by
      rw [← rpow_mul_natCast a.le,← rpow_add a,← rpow_add a]
      congr 1
      push_cast
      ring


end
end GoldbachReview
