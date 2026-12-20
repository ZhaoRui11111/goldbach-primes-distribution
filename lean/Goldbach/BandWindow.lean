import BandTriple

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.ExponentialSums (vanDerCorput_integral_second_deriv)
variable {η X W F α r D B : ℝ} {j : ℤ} {w a d : ℝ → ℂ}

def bandWindow (t : ℝ) := primeCutoff (1/6) ((2*t-1)/3)

lemma bandWindow_one (t : ℝ) (ht : t ∈ Set.Icc (1:ℝ) 2) : bandWindow t = 1 :=
  primeCutoff_one (by norm_num) (by linarith [ht.1]) (by linarith [ht.2])

lemma bandWindow_support {t : ℝ} (ht : bandWindow t ≠ 0) : 3/4 < t ∧ t < 7/2 := by
  obtain ⟨a,b⟩ := primeCutoff_support (show (0:ℝ) < 1/6 by norm_num) (by norm_num) ht
  constructor <;> linarith

lemma bandWindow_smooth : ∃ C : ℝ, 0 < C ∧ Nonempty (Smooth3 bandWindow C) := by
  have h : ContDiff ℝ ∞ bandWindow :=
    (primeCutoff_smooth _).comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => (2*t-1)/3))
  have z (t : ℝ) (ht : t < 3/4 ∨ 7/2 < t) :
      bandWindow t = 0 ∧ deriv bandWindow t = 0 := by
    have g : bandWindow =ᶠ[nhds t] fun _ => 0 := by
      rcases ht with ht|ht
      · filter_upwards [gt_mem_nhds ht] with y hy
        exact Classical.byContradiction fun m => (bandWindow_support m).1.not_ge hy.le
      · filter_upwards [lt_mem_nhds ht] with y hy
        exact Classical.byContradiction fun m => (bandWindow_support m).2.not_ge hy.le
    exact ⟨g.eq_of_nhds,((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq g).deriv⟩
  have l := z (1/2) (by norm_num)
  have r := z 4 (by norm_num)
  obtain ⟨p,q,d,b⟩ := contDeriv h
  obtain ⟨p₁,q₁,d₁,b₁⟩ := contDeriv q
  obtain ⟨p₂,q₂,d₂,b₂⟩ := contDeriv q₁
  obtain ⟨_,_,d₃,b₃⟩ := contDeriv q₂
  refine ⟨max 1 (max d (max d₁ (max d₂ d₃))),lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    ⟨⟨_,_,_,⟨fun x _ => p x,q.continuous.continuousOn⟩,⟨fun x _ => p₁ x,
      q₁.continuous.continuousOn⟩,⟨fun x _ => p₂ x,q₂.continuous.continuousOn⟩,
      ⟨l.1,r.1⟩,⟨l.2,r.2⟩,?_⟩⟩⟩
  intro x hx
  have a : x ∈ wideRange := ⟨by linarith [hx.1],hx.2⟩
  exact ⟨(b x a).trans (by simp),(b₁ x a).trans (by simp),(b₂ x a).trans (by simp),
    (b₃ x a).trans (by simp)⟩

end
end GoldbachReview
