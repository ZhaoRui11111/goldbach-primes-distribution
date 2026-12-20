import ExceptionalMoment
import Mathlib.Analysis.SpecialFunctions.SmoothTransition


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open scoped ArithmeticFunction.zeta

variable {ι : Type*} {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {s : Finset ι}
  {v : ι → ℝ} {k : ι → ℕ} {f : ι → ArithmeticFunction ℝ} {c : Cutoff}
  {X h A : ℝ}


omit [NeZero q] in
lemma PrimeLayer.restrict (r : PrimeLayer s v k f c W J X A h)
    {T : Finset (Sample q)} (sub : T ⊆ W) (ne : T.Nonempty) :
    PrimeLayer s v k f c T J X A h :=
  ⟨r.small,r.kind,ne,r.j1,fun z hz => r.heights z (sub hz),r.vpos,
    fun i hi z hz => r.large i hi z (sub hz),r.prod,r.height,r.pos,r.bandLo,r.bandHi⟩

/-- No smooth moment or Fourier bound is assumed of a layer. The two
    disjoint parts cover the original samples by splitSamples. -/
def processedLayers (ι : Type*) (hc : ContDiff ℝ ∞ c.g) (X δ θ ν σ : ℝ) : Prop :=
  ∀ {q J : ℕ} [NeZero q] {s : Finset ι} {k : ι → ℕ} {v : ι → ℝ}
    {f : ι → ArithmeticFunction ℝ} {h : ℝ} {W : Finset (Sample q)},
    PrimeLayer s v k f c W J X (X^δ) h → (∀ z ∈ W, (ch z).IsPrimitive) →
    (∀ z ∈ exceptions s k f hc W, q = 1 ∧
      ‖boxCoeff s k f c X z‖ ≤ boxCost (X^δ) / heightWeight z.2) ∧
    (∑ z ∈ exceptions s k f hc W, ‖boxCoeff s k f c X z‖^(31/16:ℝ)) ≤
      boxCost (X^δ)^(31/16:ℝ) * heightCost ∧
    ∀ T ⊆ retained s k f hc W, T.Nonempty → layerSaving s v (lengths k) T X h θ ν σ

theorem processLayers (hc : ContDiff ℝ ∞ c.g) {δ θ ν σ : ℝ}
    (a : Allowance X (X^δ)) (b : WeightBudget c X (X^δ))
    (layers : poissonLayers ι X δ θ ν σ) : processedLayers ι hc X δ θ ν σ := by
  intro q J inst s k v f h W r prim
  have ax : X^δ ≤ X := by linarith [a.big,a.budget]
  refine ⟨?_,r.exception_moment hc a.logsOnly ax r.prod b prim,?_⟩
  · intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    exact r.exceptional a.logsOnly ax r.prod b m (prim z m) e
  intro T sub ne
  have t : T ⊆ W := sub.trans (filter_subset _ _)
  have u := r.restrict t ne
  apply layers hc u
  apply b.regular a u (fun z hz => prim z (t hz))
  intro _ i hi kind z hz
  have good := (mem_filter.mp (sub hz)).2
  exact (lt_of_not_ge fun bad => good ⟨i,hi,kind,bad⟩).le

theorem baseProcessed (ι : Type*) (hc : ContDiff ℝ ∞ c.g) :
    ∀ᶠ X : ℝ in atTop, processedLayers ι hc X (1/1000000) (3/7) (43/100) (9/3200) := by
  have dp : (0:ℝ) < 1/1000000 := by norm_num
  filter_upwards [eventuallyAllowance dp (by norm_num),
    eventuallyWeightBudget hc dp,basePoisson ι] with X a b l using processLayers hc a b l

theorem improvedProcessed (ι : Type*) (hc : ContDiff ℝ ∞ c.g) {θ : ℝ} (t : θ < 1/2) :
    ∃ ν δ σ : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ 0 < δ ∧ 0 < σ ∧
      σ = min (3/64) (1-2*ν)/2 ∧
      ∀ᶠ X : ℝ in atTop, processedLayers ι hc X δ θ ν σ := by
  obtain ⟨ν,δ,σ,u,n,dp,sp,e,ds,ev⟩ := improvedEventually ι t
  refine ⟨ν,δ,σ,u,n,dp,sp,e,?_⟩
  filter_upwards [eventuallyAllowance dp ds,eventuallyWeightBudget hc dp,ev]
    with X a b l using processLayers hc a b (poissonTransfer a l)

/-- One explicit cutoff works for both levels and all X. -/
def standardCutoff : Cutoff where
  g x := Real.smoothTransition (2-x)
  low x hx := Real.smoothTransition.one_of_one_le (by linarith)
  high x hx := Real.smoothTransition.zero_of_nonpos (by linarith)
  bounds _ := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem standardCutoff_smooth : ContDiff ℝ ∞ standardCutoff.g :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem standardCutoff_antitone : Antitone standardCutoff.g :=
  fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_left h 2)

/-- The two endpoints share exactly the same fixed smooth cutoff. -/
theorem standardLayers (ι : Type*) :
    (∀ᶠ X : ℝ in atTop, processedLayers ι standardCutoff_smooth X
      (1/1000000) (3/7) (43/100) (9/3200)) ∧
    ∀ θ : ℝ, 0 < θ → θ < 1/2 →
      ∃ ν δ σ : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ 0 < δ ∧ 0 < σ ∧
      σ = min (3/64) (1-2*ν)/2 ∧
      ∀ᶠ X : ℝ in atTop, processedLayers ι standardCutoff_smooth X δ θ ν σ :=
  ⟨baseProcessed ι standardCutoff_smooth,fun _ _ ht => improvedProcessed ι standardCutoff_smooth ht⟩

end
end GoldbachReview
