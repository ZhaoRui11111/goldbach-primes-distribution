import FejerEnvelope

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

def fejerMove (L x : ℝ) (f : ℝ → ℝ) (y : ℝ) := f ((x-y)/L)/L

lemma fejerMove_mass (lp : 0 < L) {f : ℝ → ℝ} (i : Integrable f) (x : ℝ) :
    Integrable (fejerMove L x f) ∧ (∫ y, fejerMove L x f y) = ∫ y, f y := by
  have a : Integrable (fun y => f (y/L)) := (integrable_comp_div_iff f lp.ne').mpr i
  refine ⟨(a.comp_sub_left x).div_const _,?_⟩
  unfold fejerMove
  rw [integral_div,integral_sub_left_eq_self (fun y => f (y/L)) volume x]
  simp only [div_eq_mul_inv]
  rw [Measure.integral_comp_mul_right,inv_inv,abs_of_pos lp,smul_eq_mul]
  field_simp

lemma fejerMove_nonneg (lp : 0 < L) {f : ℝ → ℝ} (p : ∀ t, 0 ≤ f t) (x y : ℝ) :
    0 ≤ fejerMove L x f y := div_nonneg (p _) lp.le

def fejerValue (L : ℝ) (R : ℕ) (a b x : ℝ) :=
  ∫ y in Set.Icc a b, fejerMove L x (fejerCap R) y

lemma fejerValue_unit (lp : 0 < L) (rp : 1 ≤ R) (a b x : ℝ) :
    0 ≤ fejerValue L R a b x ∧ fejerValue L R a b x ≤ 1 := by
  have p := fejerMove_nonneg lp (fejerCap_nonneg R) x
  obtain ⟨i,t⟩ := fejerMove_mass lp (fejerCap_mass rp).1 x
  exact ⟨integral_nonneg p,(setIntegral_le_integral i (Eventually.of_forall p)).trans_eq
    (t.trans (fejerCap_mass rp).2)⟩

lemma fejerMove_tail (lp : 0 < L) (R : ℕ) (h : L/√(R:ℝ) < |x-y|) :
    fejerMove L x (fejerCap R) y ≤ fejerMove L x (fejerEnv R) y := by
  refine div_le_div_of_nonneg_right (fejerCap_tail R ?_) lp.le
  rw [abs_div,abs_of_pos lp,lt_div_iff₀ lp,one_div,inv_mul_eq_div]
  exact h

lemma fejer_window_range (ord : I.OrdConnected) (sub : I ⊆ Set.Ioo 0 (N:ℝ)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ N ∧ Set.Ioo a b ⊆ I ∧ I ⊆ Set.Icc a b := by
  rcases I.eq_empty_or_nonempty with rfl|p
  · exact ⟨0,0,le_rfl,le_rfl,Nat.cast_nonneg _,by simp,Set.empty_subset _⟩
  have l : (0:ℝ) ∈ lowerBounds I := fun _ hi => (sub hi).1.le
  have u : (N:ℝ) ∈ upperBounds I := fun _ hi => (sub hi).2.le
  have lb : BddBelow I := ⟨_,l⟩
  have ub : BddAbove I := ⟨_,u⟩
  refine ⟨sInf I,sSup I,le_csInf p l,csInf_le_csSup p lb ub,csSup_le p u,?_,
    fun _ hi => ⟨csInf_le lb hi,le_csSup ub hi⟩⟩
  intro t ht
  obtain ⟨a,m,h⟩ := exists_lt_of_csInf_lt p ht.1
  obtain ⟨b,n,k⟩ := exists_lt_of_lt_csSup p ht.2
  exact ord.out m n ⟨h.le,k.le⟩

end
end GoldbachReview
