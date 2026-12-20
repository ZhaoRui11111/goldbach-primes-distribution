import TailLayer

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

namespace GoldbachReview

open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open MeasureTheory



variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}


lemma tail_sum {ι : Type*} {C : ℝ} (S : Finset ι) (a b : ι → ℂ)
    (c : (S.card:ℝ) ≤ C) (lp : 0 ≤ L) (v : ∀ i ∈ S, ‖a i-b i‖ ≤ L) :
    ‖(∑ i ∈ S, a i) - ∑ i ∈ S, b i‖ ≤ C*L := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum v).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right c lp

variable {s : Finset ℕ} {a : ℕ → ArithmeticFunction ℝ} {d : ℕ → ℕ}
  {f q : ℕ} [NeZero q] [NeZero f]

theorem TailScale.response (h : TailScale X B) (fp : 1 ≤ F) (ef : f ≤ maxSource X F)
    (dv : f ∣ q) (hs : s.card ≤ 10) (act : Active s d X η) (hp : 0 < η) (hu : η ≤ 1)
    (kind : ∀ i ∈ s, InputKind (muCut X) (a i))
    (u : Indices s) (b : ZMod q) (x y : ℝ) :
    let R := arcResponse q (sampleLayer f (windowHeight X F B) s d a standardCutoff_smooth X u)
      (boxCoeff s d a standardCutoff X)
      (arcKernel (primeCutoff_smooth η) X (volumeScale s d)) b
    ‖R x - R y‖ ≤ 3*X^4*|x-y| := by
  have p := h.pos
  dsimp only [arcResponse]
  rw [show 3*X^4*|x-y| = 3*X*(X*X*(X*|x-y|)) by ring]
  refine tail_sum _ _ _ (h.layer_size fp ef s d a u) (by positivity) ?_
  intro z m
  rw [← mul_sub,norm_mul,norm_mul]
  have e := (tail_kernel h.pos (zero_lt_one.trans_le (volume_one s d)) act.2 hp hu z.2 x y).trans
    (mul_le_mul_of_nonneg_right h.kernel (abs_nonneg _))
  exact mul_le_mul (mul_le_mul (h.factor fp ef dv b.val m) (h.coeff fp ef hs act kind m)
    (norm_nonneg _) p.le) e (norm_nonneg _) (by positivity)

theorem TailScale.rest (h : TailScale X B) (fp : 1 ≤ F)
    (hs : s.card ≤ 10) (act : Active s d X η) (hp : 0 < η) (hu : η ≤ 1)
    (kind : ∀ i ∈ s, InputKind (muCut X) (a i))
    (b : ℕ) (σ x y : ℝ) :
    let R := arcRest q b s d a standardCutoff_smooth X F B σ
      (arcKernel (primeCutoff_smooth η) X (volumeScale s d))
    ‖R x - R y‖ ≤ 3*X^6*|x-y| := by
  have p := h.pos
  have w : (((range (maxSource X F)).filter (fun i => i+1 ∣ q)).card:ℝ) ≤ X := by
    refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
    rw [card_range]
    exact tail_source_limit h.scale fp
  have d' (t : ℝ) : ((leftKeys s d X t σ).card:ℝ) ≤ X :=
    (Nat.cast_le.mpr (card_filter_le ..)).trans ((layer_count hs h.scale).trans h.keys)
  dsimp only [arcRest]
  rw [show 3*X^6*|x-y| = X*(X*(3*X^4*|x-y|)) by ring]
  refine tail_sum _ _ _ w (by positivity) ?_
  intro i hi
  obtain ⟨m,dv⟩ := mem_filter.mp hi
  refine tail_sum _ _ _ (d' _) (by positivity) ?_
  exact fun u _ => h.response fp (mem_range.mp m) dv hs act hp hu kind u (b:ZMod q) x y

end
end GoldbachReview
