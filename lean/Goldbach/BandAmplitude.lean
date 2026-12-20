import BandChain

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

lemma bandAtom_bound (ha : ContDiff ℝ ∞ a) (n m : ℕ) (nm : n+m ≤ 4) :
    ∃ D : ℝ, 0 < D ∧ ∀ {η α y : ℝ}, 0 < η → η ≤ 1 → 0 < α → α ≤ 3072 → |y| ≤ 1 →
    ‖iteratedDeriv n (bandAtom a m η α) y‖ ≤ D/η^4 := by
  induction n generalizing a m with
  | zero =>
    obtain ⟨C,cp,h⟩ := primeCutoff_derivatives m
    obtain ⟨B,b⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
      ha.continuous.continuousOn
    have v : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨max B 1*C,by positivity,?_⟩
    intro η α y hp hu _ _ hy
    rw [iteratedDeriv_zero,bandAtom,mul_div_assoc]
    refine arc_mul_bound ((b y (_root_.abs_le.mp hy)).trans (le_max_left _ _)) ((h η hp _).trans ?_)
    exact div_le_div_of_nonneg_left cp.le (by positivity)
      (pow_le_pow_of_le_one hp.le hu (by omega))
  | succ n ih =>
    obtain ⟨C,cp,h⟩ := ih (contDeriv ha).2.1 m (by omega)
    obtain ⟨B,bp,b⟩ := ih (bandStep_smooth ha) (m+1) (by omega)
    refine ⟨C+3072*B,by positivity,?_⟩
    intro η α y hp hu ap au hy
    rw [bandAtom_rec ha,add_div,mul_div_assoc]
    refine (norm_add_le ..).trans
      (add_le_add (h hp hu ap au hy) (arc_mul_bound ?_ (b hp hu ap au hy)))
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap]

lemma band_off (w : ℝ → ℂ) (X W : ℝ) (n : ℕ) {y : ℝ} (hy : 1/2 < |y|) :
    iteratedDeriv n (logTest w X W) y = 0 := by
  have h : logTest w X W =ᶠ[nhds y] (fun _ => 0) := by
    filter_upwards [(isOpen_lt (continuous_const (y:=(1/2:ℝ)))
      (show Continuous (fun u : ℝ => |u|) by fun_prop)).mem_nhds hy] with u hu
    exact logTest_support w X W (le_of_lt hu)
  have t : iteratedDeriv n (fun _ : ℝ => (0:ℂ)) = fun _ => 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ,ih]; ext; simp
  rw [h.iteratedDeriv_eq n,t]

theorem band_log_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ {X W η : ℝ}, 0 < X → 0 < W → W ≤ 3072*X → 0 < η → η ≤ 1 →
    ∀ {n : ℕ}, n ≤ 4 → ∀ y, ‖iteratedDeriv n (logTest (primeCutoff η) X W) y‖ ≤ D/η^4 := by
  let v := fun y : ℝ => (logWindow y:ℂ)
  have vs : ContDiff ℝ ∞ v :=
    contDiff_iff_contDiffAt.mpr fun _ => complex_lift logWindow_smooth.contDiffAt
  have all (n : ℕ) := bandAtom_bound vs (min n 4) 0 (by omega)
  choose C cp h using all
  have p : 0 < ∑ i ∈ range 5, C i := sum_pos (fun i _ => cp i) (by simp)
  refine ⟨_,p,?_⟩
  intro X W η xp wp wu hp hu n hn y
  by_cases hy : |y| ≤ 1
  · have eq : logTest (primeCutoff η) X W = bandAtom v 0 η (W/X) := by
      funext x
      simp [logTest,bandAtom,v,div_mul_eq_mul_div]
    rw [eq]
    have t := h n hp hu (div_pos wp xp) ((div_le_iff₀ xp).mpr wu) hy
    rw [min_eq_left hn] at t
    exact t.trans (div_le_div_of_nonneg_right (single_le_sum (f:=C)
      (fun i _ => (cp i).le) (mem_range.mpr (by omega))) (by positivity))
  · rw [band_off _ _ _ _ (by linarith),norm_zero]
    positivity

end
end GoldbachReview
