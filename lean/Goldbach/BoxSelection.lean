import DualTest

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
open scoped ArithmeticFunction.zeta

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ θ ν δ K : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}


variable {q : ℕ} [NeZero q] {hc : ContDiff ℝ ∞ c.g}


lemma effective_setup (bp : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∀ {F : ℝ}, 1 ≤ F → ∀ (η : ℝ) {r : ℕ}, r < 5 →
    ∀ u ∈ activeSet (slots r) (depth X) X η,
      GroupSetup (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff X F B η := by
  filter_upwards [eventuallyAllowance (δ:=1/2) (by norm_num) le_rfl,
    eventually_ge_atTop 8388608,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X a x lg
  intro F fp η r hr u hu
  have hs := slots_small hr
  have act := (mem_filter.mp hu).2
  have xp : 0 < X := by linarith
  have ax : X^(1/2:ℝ) ≤ X := by linarith [a.budget,a.big]
  have kind : ∀ i ∈ slots r, InputKind (muCut X) (ingredients (muCut X) r i) :=
    fun _ _ => ingredients_kind _ _ _
  refine ⟨x,lg,fp,bp,⟨0,mem_range.mpr (by omega)⟩,hs,act,?_,
    box_mean_square hs act a.logsOnly ax x lg fp bp kind standardCutoff⟩
  exact inputFactors (k:=extendIndex u) 1 standardCutoff a.logsOnly hs kind
    (fun _ hi => box_lengths a.logsOnly ax
      (act.2.trans (mul_le_mul_of_nonneg_right (by linarith [a.big]) xp.le)) hi)

structure BoxSelection (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B δ θ ν σ K C : ℝ) : Prop where
  sources : AllSources s k f hc X F B δ θ ν σ K
  moment : (∑ z ∈ picked s k f hc X F B σ, ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) ≤ log X^C
  rest : ∀ {q : ℕ} [NeZero q], (q:ℝ)*F ≤ X^(1/2:ℝ) →
    ∀ u ∈ leftKeys s k X (q*F) σ,
      (sampleLayer q (windowHeight X F B) s k f hc X u).Nonempty →
        radius (sampleLayer q (windowHeight X F B) s k f hc X u)^2 /
          (q*F*quota X s (threshold X u)) ≤ X^(-(ν+θ)/2)
  total : energyCost s k f hc X F B σ ≤ log X^C * X^(-(ν+θ)/2)

variable {C : ℝ}

theorem BoxSelection.dual (b : BoxSelection s k f hc X F B δ θ ν σ K C)
    {u : SourcePoint → ℂ} {M U : ℝ} (mp : 0 ≤ M)
    (mass : (∑ z ∈ picked s k f hc X F B σ, ‖u z‖^2) ≤ U)
    (col : ∀ z ∈ picked s k f hc X F B σ, ‖u z‖^2 ≤ M) :
    ‖∑ z ∈ picked s k f hc X F B σ, sourceCoeff s k f c X z * u z‖^2 ≤
      (log X^C)^(32/31:ℝ) * U^(30/31:ℝ) * M^(1/31:ℝ) :=
  dual_test b.moment mass col mp

def SelectedBoxes (B X δ θ ν σ K C : ℝ) : Prop :=
  ∀ {F : ℝ}, 1 ≤ F → F ≤ X^(1/2:ℝ) → ∀ (η : ℝ) {r : ℕ}, r < 5 →
    ∀ u ∈ activeSet (slots r) (depth X) X η,
      BoxSelection (slots r) (extendIndex u) (ingredients (muCut X) r)
        standardCutoff_smooth X F B δ θ ν σ K C

set_option maxRecDepth 4000 in
theorem selectedBoxes_of_actual (bp : 0 ≤ B) (sp : 0 < σ) (kp : 1 ≤ K)
    (h : ∀ᶠ X in atTop, ActualLayers B X δ θ ν σ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X in atTop, SelectedBoxes B X δ θ ν σ K C := by
  obtain ⟨C,cp,t⟩ := (pickLoss_bound bp kp).add (boxLoss_bound bp)
  refine ⟨C,cp,?_⟩
  filter_upwards [effective_setup bp,h,t,eventually_gt_atTop 1] with X a v l x
  intro F fp fm η r hr u hu
  have g := a fp η hr u hu
  have b : AllSources (slots r) (extendIndex u) (ingredients (muCut X) r)
      standardCutoff_smooth X F B δ θ ν σ K :=
    fun {_} [_] big => (v fp big η hr).2 u hu
  have pl : 0 ≤ pickLoss X B K := le_trans (by positivity) (picked_moment b g sp fm)
  have ll : pickLoss X B K + boxLoss X B ≤ log X^C := l.2
  refine ⟨b,(picked_moment b g sp fm).trans
    ((le_add_of_nonneg_right (boxLoss_pos x B)).trans ll),?_,?_⟩
  · intro q inst big i hi ne
    exact (b big).remainder i (mem_filter.mp hi).2 ne
  · have xp : 0 < X := by linarith
    exact (total_energyCost b g).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left pl).trans ll) (by positivity))

/-- The base branch uses baseActual and does not appeal to improvedSelection. -/
theorem baseSelection (bp : 0 ≤ B) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 ≤ C ∧ ∀ᶠ X in atTop,
      SelectedBoxes B X (1/1000000) (3/7) (43/100) (9/3200) K C := by
  obtain ⟨K,kp,h⟩ := baseActual bp
  obtain ⟨C,cp,t⟩ := selectedBoxes_of_actual bp (by norm_num) kp h
  exact ⟨K,C,kp,cp,t⟩

theorem improvedSelection (bp : 0 ≤ B) (t : θ < 1/2) :
    ∃ ν δ σ K C : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ θ < (ν+θ)/2 ∧
      0 < δ ∧ 0 < σ ∧ σ = min (3/64) (1-2*ν)/2 ∧ 1 ≤ K ∧ 0 ≤ C ∧
      ∀ᶠ X in atTop, SelectedBoxes B X δ θ ν σ K C := by
  obtain ⟨ν,δ,σ,K,u,n,dp,sp,e,kp,h⟩ := improvedActual bp t
  obtain ⟨C,cp,v⟩ := selectedBoxes_of_actual bp sp kp h
  exact ⟨ν,δ,σ,K,C,u,n,by linarith [(max_lt_iff.mp u).1],dp,sp,e,kp,cp,v⟩

end
end GoldbachReview
