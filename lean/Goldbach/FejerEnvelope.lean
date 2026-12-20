import FejerExpansion
import MainArcTails

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

def fejerCap (R : ℕ) := (Set.Icc (-(1/2:ℝ)) (1/2)).indicator (fejerCore R)
def fejerRay (R : ℕ) := (Set.Ioi (1/√(R:ℝ))).indicator (fun t => t^(-(2:ℝ))/R)
def fejerEnv (R : ℕ) (t : ℝ) := fejerRay R t + fejerRay R (-t)

lemma fejerCap_nonneg (R : ℕ) (x : ℝ) : 0 ≤ fejerCap R x :=
  Set.indicator_nonneg (fun y _ => fejerCore_nonneg R y) x

lemma fejerRay_nonneg (R : ℕ) (x : ℝ) : 0 ≤ fejerRay R x := by
  unfold fejerRay
  apply Set.indicator_nonneg
  intro t ht
  have p := (by positivity : 0 ≤ 1/√(R:ℝ)).trans_lt (Set.mem_Ioi.mp ht)
  positivity

lemma fejerEnv_nonneg (R : ℕ) (x : ℝ) : 0 ≤ fejerEnv R x :=
  add_nonneg (fejerRay_nonneg _ _) (fejerRay_nonneg _ _)

lemma fejerCap_mass (rp : 1 ≤ R) : Integrable (fejerCap R) ∧ (∫ t, fejerCap R t) = 1 := by
  unfold fejerCap
  rw [integrable_indicator_iff measurableSet_Icc,integral_indicator measurableSet_Icc]
  exact ⟨(fejerCore_cont R).integrableOn_Icc,fejerCore_mass rp⟩

lemma fejerRay_mass (rp : 1 ≤ R) : Integrable (fejerRay R) ∧ (∫ t, fejerRay R t) = 1/√(R:ℝ) := by
  have p : 0 < (R:ℝ) := Nat.cast_pos.mpr rp
  have c : 0 < 1/√(R:ℝ) := by positivity
  have h : -(2:ℝ) < -1 := by norm_num
  unfold fejerRay
  rw [integrable_indicator_iff measurableSet_Ioi,integral_indicator measurableSet_Ioi]
  refine ⟨(integrableOn_Ioi_rpow_of_lt h c).div_const _,?_⟩
  rw [integral_div,integral_Ioi_rpow_of_lt h c,show -(2:ℝ)+1 = -1 by norm_num,rpow_neg_one]
  field_simp
  nlinarith [sq_sqrt p.le]

lemma fejerEnv_mass (rp : 1 ≤ R) : Integrable (fejerEnv R) ∧ (∫ t, fejerEnv R t) = 2/√(R:ℝ) := by
  obtain ⟨i,b⟩ := fejerRay_mass rp
  have n : Integrable (fun t => fejerRay R (-t)) := by
    simpa only [zero_sub] using i.comp_sub_left 0
  refine ⟨i.add n,?_⟩
  unfold fejerEnv
  rw [integral_add i n,integral_neg_eq_self,b]
  ring

lemma fejerCap_tail (R : ℕ) (p : 1/√(R:ℝ) < |x|) :
    fejerCap R x ≤ fejerEnv R x := by
  unfold fejerCap
  by_cases hx : x ∈ Set.Icc (-(1/2:ℝ)) (1/2)
  · rw [Set.indicator_of_mem hx]
    have g : 0 < |x| := lt_of_le_of_lt (by positivity) p
    have d : fejerRay R |x| = |x|^(-(2:ℝ))/R := Set.indicator_of_mem (Set.mem_Ioi.mpr p) _
    refine (fejerCore_decay R g (_root_.abs_le.mpr hx)).trans ?_
    have m : (1/(2*|x|))^2/R ≤ fejerRay R |x| := by
      rw [d,rpow_neg g.le,rpow_two,div_pow,one_pow,← one_div]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one
        (by positivity) (pow_le_pow_left₀ g.le (by linarith) _)) (by positivity)
    refine m.trans ?_
    unfold fejerEnv
    rcases le_total 0 x with hp|hp
    · rw [abs_of_nonneg hp]
      exact le_add_of_nonneg_right (fejerRay_nonneg ..)
    · rw [abs_of_nonpos hp]
      exact le_add_of_nonneg_left (fejerRay_nonneg ..)
  · rw [Set.indicator_of_notMem hx]
    exact fejerEnv_nonneg ..

end
end GoldbachReview
