import GaussSmoothing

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

variable {q a n : ℕ} [NeZero q] {s t : Source}

open scoped Topology

def primeStep (x : ℝ) := (smoothTransition x : ℂ)

lemma primeStep_smooth : ContDiff ℝ ∞ primeStep :=
  contDiff_iff_contDiffAt.mpr fun _ => complex_lift smoothTransition.contDiffAt

lemma primeStep_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖iteratedDeriv n primeStep x‖ ≤ C := by
  have h := primeStep_smooth.continuous_iteratedDeriv n (by simp)
  obtain ⟨D,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn h.continuousOn
  have tp : 0 < max D 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max D 1,tp,fun x => ?_⟩
  by_cases m : x ∈ Set.Icc (0:ℝ) 1
  · exact (b x m).trans (le_max_left _ _)
  have w : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ primeStep =ᶠ[𝓝 x] fun _ => c := by
    simp only [Set.mem_Icc,not_and_or,not_le] at m
    rcases m with m|m
    · refine ⟨0,by simp,?_⟩
      filter_upwards [gt_mem_nhds m] with y hy
      simp [primeStep,smoothTransition.zero_of_nonpos hy.le]
    · refine ⟨1,by simp,?_⟩
      filter_upwards [lt_mem_nhds m] with y hy
      simp [primeStep,smoothTransition.one_of_one_le hy.le]
  obtain ⟨c,hc,wc⟩ := w
  rw [wc.iteratedDeriv_eq n]
  cases n with
  | zero => simpa using hc.trans (le_max_right D 1)
  | succ n =>
    have t : iteratedDeriv n (fun _ : ℝ => (0:ℂ)) = fun _ => 0 := by
      clear h b
      induction n with
      | zero => simp
      | succ n ih => rw [iteratedDeriv_succ,ih]; ext; simp
    rw [iteratedDeriv_succ']
    have v : deriv (fun _ : ℝ => c) = fun _ => 0 := by ext; simp
    rw [v,t,norm_zero]
    exact tp.le

def shiftedStep (η t x : ℝ) := primeStep (η⁻¹ * (x - t))

lemma shiftedStep_smooth (η t : ℝ) (n : ℕ) :
    ContDiff ℝ n (shiftedStep η t) := by
  exact (primeStep_smooth.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).comp
    (by fun_prop : ContDiff ℝ n (fun x => η⁻¹*(x-t)))

lemma shiftedStep_bound {η C : ℝ} (hp : 0 < η) (n : ℕ)
    (b : ∀ t, ‖iteratedDeriv n primeStep t‖ ≤ C) (t x : ℝ) :
    ‖iteratedDeriv n (shiftedStep η t) x‖ ≤ C/η^n := by
  have h : ContDiff ℝ n primeStep := primeStep_smooth.of_le (by simp)
  have z := iteratedDeriv_comp_sub_const n (fun x => primeStep (η⁻¹*x)) t
  rw [iteratedDeriv_comp_const_smul h] at z
  unfold shiftedStep
  rw [z,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_pow,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (b _) (by positivity)

/-- Every fixed order of differentiation costs only the corresponding
    power of the reciprocal smoothing scale. -/
theorem primeCutoff_derivatives (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ η : ℝ, 0 < η → ∀ x, ‖iteratedDeriv n (primeCutoff η) x‖ ≤ D/η^n := by
  obtain ⟨C,p,b⟩ := primeStep_bound n
  refine ⟨C+C,by positivity,fun η hp x => ?_⟩
  have e : primeCutoff η = shiftedStep η η - shiftedStep η (2-η) := by
    funext y
    simp only [primeCutoff,primeWindow,Pi.sub_apply,shiftedStep,primeStep,div_eq_inv_mul,
      Complex.ofReal_sub]
  rw [e,iteratedDeriv_sub (shiftedStep_smooth η η n).contDiffAt
    (shiftedStep_smooth η (2-η) n).contDiffAt,add_div]
  exact (norm_sub_le _ _).trans (add_le_add (shiftedStep_bound hp n b _ _)
    (shiftedStep_bound hp n b _ _))

end
end GoldbachReview
