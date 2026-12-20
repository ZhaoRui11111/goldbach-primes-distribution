import HeightFold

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
variable {G C : ℝ}

def highPrice (X D : ℝ) :=
  (foldCost X)^2 * (D^2 * (4*(12*(1+log X)^2 * fixedLoss X)))

lemma fixedLoss_pos (x : 1 < X) : 0 ≤ fixedLoss X := by
  have u := meanLoss_nonneg x
  have h := sieveConst_pos
  unfold fixedLoss
  positivity

lemma highPrice_pos (x : 1 < X) (D : ℝ) : 0 ≤ highPrice X D := by
  have h := fixedLoss_pos x
  unfold highPrice
  positivity

theorem high_mode (hw : ContDiff ℝ ∞ w) (xp : 8388608 ≤ X) (a : Allowance X (X^(1/2:ℝ)))
    (η : ℝ) (j : ℤ) (i : ℕ) (d : ℝ)
    (hc : ∀ W, 0 < W → W ≤ 3072*X → ∀ t, |t| ≤ 2*2^i →
      ‖arcKernel hw X W j t‖ ≤ d/(j:ℝ)^2) :
    IntegrableOn (fun y => ‖modeFold hw X η i j y‖^2) (Set.Ioc 0 1) ∧
    X * (∫ y in Set.Ioc (0:ℝ) 1, ‖modeFold hw X η i j y‖^2) ≤
      highPrice X d * 2^i / (j:ℝ)^4 := by
  have pp := fixedLoss_pos a.scale
  let D := (d/(j:ℝ)^2)^2 * (4*2^i*(12*(1+log X)^2 * fixedLoss X))
  have z : highPrice X d * 2^i / (j:ℝ)^4 = foldCost X ^ 2 * D := by
    unfold D highPrice
    ring
  rw [z]
  refine arcFold_integral a.scale η (heightBox hw X i j) D (by unfold D; positivity)
    (fun _ _ _ _ => rayPiece_measurable _ _ _ _ _ _) ?_
  intro r hr u m
  have act := (mem_filter.mp m).2
  have fp : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have p := fixed_source_mass (slots_small hr) act a.logsOnly (by linarith [a.budget,a.big])
    xp fp (fun k _ => ingredients_kind _ r k) standardCutoff j
  exact ray_integral hw a.scale _ j
    (hc _ (zero_lt_one.trans_le (volume_one _ _)) act.2) p

lemma high_price_log (g : 0 ≤ G) (cp : 0 < C) :
    LogBound (fun X => (8*(1+log X)) * (4*highPrice X (C*log X^(4*G+80)))) := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have e := (LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l
  have f : LogBound foldCost :=
    (LogBound.const (by norm_num : (0:ℝ) ≤ 1024)).mul (e.pow 10)
  have t : LogBound fixedLoss := (LogBound.const (show
      0 ≤ sieveConst * (8388608+1) * 8388608 by have := sieveConst_pos; positivity)).mul meanLoss_bound
  have p := (LogBound.const cp.le).mul (LogBound.lg.rpow (by positivity : 0 ≤ 4*G+80))
  have u := LogBound.const (by norm_num : (0:ℝ) ≤ 4)
  have d := ((LogBound.const (by norm_num : (0:ℝ) ≤ 12)).mul (l.pow 2)).mul t
  exact e.mul (u.mul ((f.pow 2).mul ((p.pow 2).mul (u.mul d))))

theorem modeFold_summable (hw : ContDiff ℝ ∞ w) (v : RealWindow η w) (xp : 1 < X)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (i : ℕ) : Summable fun j => modeFold hw X η i j x := by
  have m : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  by_cases h : ∃ p ∈ arcList X, x ∈ scaleTile X p i
  · obtain ⟨⟨q,a⟩,hp,t⟩ := h
    have l : 1 ≤ q := (arcList_iff.mp hp).1.1
    let inst : NeZero q := ⟨by omega⟩
    simp_rw [fun j => modeFold_eq hw xp η j m hp t]
    exact (arcMode_sum (by linarith : 0 < X) hw v q a _).summable
  · push Not at h
    have z (j : ℤ) (r : ℕ) (u : Indices (slots r)) : heightBox hw X i j x r u = 0 :=
      sum_eq_zero fun p hp => Set.indicator_of_notMem (h p hp) _
    simp only [modeFold,arcFold,z,sum_const_zero,mul_zero,sub_zero,add_zero]
    exact summable_zero

end
end GoldbachReview
