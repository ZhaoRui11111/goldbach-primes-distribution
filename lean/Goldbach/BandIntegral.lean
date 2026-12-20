import BandAmplitude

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

def bandShift (a : ℝ → ℂ) (n : ℕ) (u x : ℝ) := iteratedDeriv n a (x-2+u)

def bandIntegral (a v : ℝ → ℂ) (n : ℕ) (u : ℝ) := arcOsc (bandShift a n u) v

lemma band_integral_deriv (ha : ContDiff ℝ ∞ a) (n : ℕ)
    (db : ∀ y, ‖iteratedDeriv (n+1) a y‖ ≤ D) (u : ℝ) (j : ℤ) (α : ℝ) :
    HasDerivAt (bandIntegral a (bandWave j α) n)
      (bandIntegral a (bandWave j α) (n+1) u) u := by
  let g := fun (m : ℕ) (t x : ℝ) => bandShift a m t x * bandWave j α x
  let μ := volume.restrict (Set.Ioc (1/2:ℝ) 4)
  have c (m : ℕ) (t : ℝ) : Continuous (g m t) :=
    ((band_smooth ha m).continuous.comp (show Continuous (fun x : ℝ => x-2+t)
      by fun_prop)).mul (band_cont j α)
  have b : Integrable (fun _ => D) μ := by
    exact integrableOn_const (measure_Ioc_lt_top.ne)
  have r := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=g n) (F':=g (n+1)) (x₀:=u) (s:=Set.univ) univ_mem
    (Eventually.of_forall fun t => (c n t).aestronglyMeasurable)
    ((c n u).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (c (n+1) u).aestronglyMeasurable (Eventually.of_forall fun x t _ => by
      unfold g
      rw [norm_mul,bandWave,norm_e,mul_one]
      exact db _)
    b (Eventually.of_forall fun x t _ => by
      have h := (band_deriv ha n _).scomp t ((hasDerivAt_id' t).const_add (x-2))
      rw [one_smul] at h
      exact h.mul_const _)
  have e (m : ℕ) : bandIntegral a (bandWave j α) m = fun t => ∫ x, g m t x ∂μ := by
    funext t
    exact intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 4)
  rw [e,e]
  exact r.2

lemma band_shift_weight (ha : ContDiff ℝ ∞ a) (n : ℕ) (u : ℝ) :
    Weight (bandShift a n u) (bandShift a (n+1) u) := by
  refine ⟨?_,((band_smooth ha (n+1)).continuous.comp
    (show Continuous (fun x : ℝ => x-2+u) by fun_prop)).continuousOn⟩
  intro x _
  have h := (band_deriv ha n _).scomp x (((hasDerivAt_id' x).sub_const 2).add_const u)
  rw [one_smul] at h
  exact h

end
end GoldbachReview
