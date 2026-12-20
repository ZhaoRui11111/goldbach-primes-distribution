import CircleParseval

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


/-- The Jacobian belongs in the density. This transports y to v = exp(32 y). -/
def onPositive (g : ℝ → ℂ) (v : ℝ) :=
  if 0 < v then g (log v / 32) / (32*(v:ℂ)) else 0

variable {g : ℝ → ℂ}

def halfPeriod (g : ℝ → ℂ) : Prop := ∀ y, 1/2 ≤ |y| → g y = 0

lemma positive_off (u : halfPeriod g) {v : ℝ} (h : v ≤ exp (-16) ∨ exp 16 ≤ v) :
    onPositive g v = 0 := by
  unfold onPositive
  split
  · rename_i p
    have a : 1/2 ≤ |log v / 32| := by
      rcases h with l|r
      · exact le_trans (by linarith [(log_le_iff_le_exp p).mpr l]) (neg_le_abs _)
      · exact le_trans (by linarith [(le_log_iff_exp_le p).mpr r]) (le_abs_self _)
    rw [u _ a,zero_div]
  · rfl

lemma positive_compact (u : halfPeriod g) : HasCompactSupport (onPositive g) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=exp (-16)) (b:=exp 16))
  intro v hv
  apply positive_off u
  simp only [Set.mem_Icc,not_and_or,not_le] at hv
  exact hv.imp le_of_lt le_of_lt

lemma positive_smooth (u : halfPeriod g) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (onPositive g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases p : 0 < v
  · have h : ContDiffAt ℝ ∞ (fun t : ℝ => g (log t/32) / (32*(t:ℂ))) v := by
      have a : ContDiffAt ℝ ∞ (fun t : ℝ => g (log t/32)) v :=
        hg.contDiffAt.comp v ((contDiffAt_log.mpr p.ne').div_const 32)
      have b : ContDiffAt ℝ ∞ (fun t : ℝ => ((1/(32*t):ℝ):ℂ)) v :=
        complex_lift (contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (by positivity))
      have h := a.mul b
      simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
      simpa only [div_eq_mul_inv,one_mul] using h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds p] with t ht
    exact ite_eq_left ht
  · refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ((not_lt.mp p).trans_lt (exp_pos (-16)))] with t ht
    exact positive_off u (Or.inl (le_of_lt ht))

def transportMap (hg : ContDiff ℝ ∞ g) (u : halfPeriod g) : 𝓢(ℝ, ℂ) :=
  (positive_compact u).toSchwartzMap (positive_smooth u hg)

lemma onPositive_exp (g : ℝ → ℂ) (y : ℝ) :
    onPositive g (exp (32*y)) = g y / (32*(exp (32*y):ℂ)) := by
  rw [onPositive,ite_eq_left (exp_pos _),log_exp,mul_div_cancel_left₀ _ (by norm_num)]

lemma exp_subst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (off : ∀ v ≤ 0, f v = 0) :
    (∫ v : ℝ, f v) = ∫ y : ℝ, (32 * exp (32*y)) • f (exp (32*y)) := by
  have t : (Set.Ioi 0).indicator f = f := by
    ext v
    by_cases p : 0 < v
    · exact Set.indicator_of_mem p f
    · exact (Set.indicator_of_notMem p f).trans (off v (not_lt.mp p)).symm
  have h := integral_comp_exp f
  rw [← integral_indicator measurableSet_Ioi,t] at h
  rw [← h]
  simp_rw [mul_smul]
  rw [integral_smul,Measure.integral_comp_mul_left (fun z => exp z • f (exp z)),
    smul_smul,abs_of_pos (by norm_num : 0 < (32:ℝ)⁻¹),mul_inv_cancel₀ (by norm_num),one_smul]

end
end GoldbachReview
