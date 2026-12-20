import HeightBound
import ArcFourthSum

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

theorem high_at_scale (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (xp : 8388608 ≤ X) (a : Allowance X (X^(1/2:ℝ)))
    (l : 1 ≤ log X) (bp : 0 < B) (i : ℕ)
    (hc : ∀ W F t : ℝ, 0 < W → W ≤ 3072*X → 1 ≤ F → |t| ≤ 2*F →
        ∀ j : ℤ, (windowHeight X F B:ℝ) < |(j:ℝ)| →
          ‖arcKernel hw X W j t‖ ≤ D / (j:ℝ)^2) :
    ∃ H : ℝ → ℝ, IntegrableOn H (Set.Ioc 0 1) ∧
    (∀ x ∈ Set.Ioc (0:ℝ) 1, ‖∑' j : ArcOutside (windowHeight X (2^i) B),
        modeFold hw X η i j x‖^2 ≤ H x) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, H x) ≤ 4*highPrice X D / log X^B := by
  let F := (2:ℝ)^i
  let J := windowHeight X F B
  have f : 1 ≤ F := one_le_pow₀ (by norm_num)
  have p := one_le_rpow l bp.le
  have u : F * log X^B ≤ (J:ℝ) := Nat.le_ceil _
  have k := (one_le_mul_of_one_le_of_one_le f p).trans u
  have jp : 1 ≤ J := by exact_mod_cast k
  have dp := highPrice_pos a.scale D
  have m (j : ℤ) (hj : j ∉ Icc (-(J:ℤ)) (J:ℤ)) := by
    have jl : (J:ℤ) < |j| := lt_of_not_ge fun le => hj (mem_Icc.mpr (_root_.abs_le.mp le))
    have jr : (J:ℝ) < |(j:ℝ)| := by exact_mod_cast jl
    exact high_mode hw xp a η j i D fun W wp wu t tu => hc W F t wp wu f tu j jr
  obtain ⟨H,ih,th,bd⟩ := arc_tail_sum (h:=modeFold hw X η i) jp (by linarith : 0 < X)
    (show 0 ≤ highPrice X D * F by positivity)
    (fun x hx => (modeFold_summable hw v a.scale hx i).subtype _)
    (fun j hj => (m j hj).1) (fun j hj => (m j hj).2)
  refine ⟨H,ih,th,bd.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  rw [← mul_assoc, mul_assoc (4 * _)]
  exact mul_le_mul_of_nonneg_left (u.trans (le_self_pow₀ k (by decide : 2 ≠ 0))) (by positivity)


end
end GoldbachReview
