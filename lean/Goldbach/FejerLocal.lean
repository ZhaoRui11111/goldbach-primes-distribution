import FejerMeasure

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

lemma fejer_local {H : ℝ} (l : Set.Ioo a b ⊆ I) (u : I ⊆ Set.Icc a b)
    (ax : H < |x-a|) (bx : H < |x-b|) (h : |x-y| ≤ H) :
    y ∈ Set.Icc a b ↔ x ∈ I := by
  obtain ⟨m,n⟩ := _root_.abs_le.mp h
  constructor
  · intro hy
    apply l
    constructor
    · by_contra! e
      rw [abs_of_nonpos (by linarith : x-a ≤ 0)] at ax
      linarith [hy.1]
    · by_contra! e
      rw [abs_of_nonneg (by linarith : 0 ≤ x-b)] at bx
      linarith [hy.2]
  · intro hx
    obtain ⟨a₁,b₁⟩ := u hx
    rw [abs_of_nonneg (by linarith : 0 ≤ x-a)] at ax
    rw [abs_of_nonpos (by linarith : x-b ≤ 0)] at bx
    exact ⟨by linarith,by linarith⟩

lemma fejerValue_far (lp : 0 < L) (rp : 1 ≤ R) (l : Set.Ioo a b ⊆ I) (u : I ⊆ Set.Icc a b)
    (ax : L/√(R:ℝ) < |x-a|) (bx : L/√(R:ℝ) < |x-b|) :
    |fejerValue L R a b x - I.indicator (fun _ => (1:ℝ)) x| ≤ 2/√(R:ℝ) := by
  let f := fejerMove L x (fejerCap R)
  let g := (Set.Icc a b).indicator f
  let v : ℝ → ℝ := if x ∈ I then f else fun _ => 0
  have fp : ∀ y, 0 ≤ f y := fejerMove_nonneg lp (fejerCap_nonneg R) x
  obtain ⟨fi,eq⟩ := fejerMove_mass lp (fejerCap_mass rp).1 x
  have gi : Integrable g := fi.indicator measurableSet_Icc
  have vi : Integrable v := by unfold v; split; exact fi; exact integrable_zero _ _ _
  have ve : (∫ y, v y) = I.indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x ∈ I
    · rw [Set.indicator_of_mem h]
      simp only [v,ite_eq_left h]
      exact eq.trans (fejerCap_mass rp).2
    · simp [v,h]
  have ge : fejerValue L R a b x = ∫ y, g y := (integral_indicator measurableSet_Icc).symm
  have p (y : ℝ) : ‖g y - v y‖ ≤ fejerMove L x (fejerEnv R) y := by
    by_cases e : |x-y| ≤ L/√(R:ℝ)
    · have he : g y = v y := by
        simp only [g,v,Set.indicator,fejer_local l u ax bx e]
        split <;> rfl
      rw [he,sub_self,norm_zero]
      exact fejerMove_nonneg lp (fejerEnv_nonneg _) _ _
    · refine le_trans (show ‖g y-v y‖ ≤ f y from ?_) (fejerMove_tail lp R (lt_of_not_ge e))
      simp only [g,v,Set.indicator]
      split_ifs <;> simp [Real.norm_of_nonneg (fp y),fp y]
  obtain ⟨i,h⟩ := fejerMove_mass lp (fejerEnv_mass rp).1 x
  rw [ge,← ve,← integral_sub gi vi,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le i (Eventually.of_forall p)).trans_eq (h.trans (fejerEnv_mass rp).2)

end
end GoldbachReview
