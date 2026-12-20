import SampleLayers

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
  {c : Cutoff} {X η F B A h δ : ℝ} {n L U r : ℕ}

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {v : ℕ → ℝ}


variable {hc : ContDiff ℝ ∞ c.g} {K θ ν σ : ℝ}

structure BoxOutcome (q J : ℕ) [NeZero q] (s : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g)
    (X h δ θ ν σ K : ℝ) : Prop where
  scale : (q:ℝ)*J ≤ X^2 ∧ ∀ i ∈ s, lengths k i ≤ X^2
  count : ((indexSet s (lastLevel X)).card:ℝ) ≤ (300*(1+log X))^10
  cover : ∀ z ∈ goodWindow q J s k f hc X, keyOf s k f c X z ∈ indexSet s (lastLevel X)
  exceptional : (∑ z ∈ exceptions s k f hc (significant q J s k f c X),
      ‖boxCoeff s k f c X z‖^(31/16:ℝ)) ≤ boxCost (logScale K X)^(31/16:ℝ) * heightCost
  special : ∀ z ∈ exceptions s k f hc (significant q J s k f c X),
    q=1 ∧ ‖boxCoeff s k f c X z‖ ≤ boxCost (logScale K X) / heightWeight z.2
  layers : ∀ u : Indices s, (sampleLayer q J s k f hc X u).Nonempty →
    PrimeLayer s (threshold X u) k f c (sampleLayer q J s k f hc X u) J X (X^δ) h ∧
    (∀ z ∈ sampleLayer q J s k f hc X u, ∀ i ∈ s,
      ‖(packets c f k i).eval z‖ < 2*threshold X u i) ∧
    layerSaving s (threshold X u) (lengths k) (sampleLayer q J s k f hc X u) X h θ ν σ

theorem BoxOutcome.sum_split (r : BoxOutcome q J s k f hc X h δ θ ν σ K)
    {D : Type*} [AddCommMonoid D] (g : Sample q → D) :
    (∑ z ∈ significant q J s k f c X, g z) =
      ∑ z ∈ exceptions s k f hc (significant q J s k f c X), g z +
      ∑ u ∈ indexSet s (lastLevel X), ∑ z ∈ sampleLayer q J s k f hc X u, g z := by
  rw [show (∑ u ∈ indexSet s (lastLevel X), ∑ z ∈ sampleLayer q J s k f hc X u, g z) =
    ∑ z ∈ goodWindow q J s k f hc X, g z from sum_fiberwise_of_maps_to r.cover g]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

set_option maxRecDepth 4000 in
theorem box_outcome (hw : HeightWindow q J X (X^δ) h)
    (a : Allowance X (X^δ)) (p : processedLayers ℕ hc X δ θ ν σ)
    (la : LogBudget X (logScale K X)) (ax : logScale K X ≤ X)
    (b : WeightBudget c X (logScale K X)) (act : Active s k X η) (hs : s.card ≤ 10)
    (kind : ∀ i ∈ s, InputKind (muCut X) (f i)) :
    BoxOutcome q J s k f hc X h δ θ ν σ K := by
  let S := significant q J s k f c X
  have prim : ∀ z ∈ S, (ch z).IsPrimitive := fun _ hz => (significant_iff.mp hz).2.1
  have prod : volumeScale s k ≤ logScale K X*X :=
    act.2.trans (mul_le_mul_of_nonneg_right (by linarith [la.big]) (by linarith [la.scale]))
  have start := initialLayer a hw act hs kind c
  refine ⟨active_scales a hw act,layer_count hs a.scale,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨v,r⟩ := start ⟨z,(mem_filter.mp hz).1⟩
    exact key_valid r a hz
  · rcases S.eq_empty_or_nonempty with e | ne
    · have kp : 0 ≤ boxCost (logScale K X) := by
        have hp : 0 < logScale K X := by linarith [la.big]
        unfold boxCost
        positivity
      rw [show significant q J s k f c X = ∅ from e,exceptions,filter_empty,sum_empty]
      have := heightCost_one
      positivity
    obtain ⟨v,r⟩ := start ne
    exact r.exception_moment hc la ax prod b prim
  · intro z hz
    obtain ⟨m,t⟩ := mem_filter.mp hz
    obtain ⟨v,r⟩ := start ⟨z,m⟩
    exact r.exceptional la ax prod b m (prim z m) t
  intro u ne
  obtain ⟨z,hz⟩ := ne
  have m := (mem_filter.mp (mem_filter.mp hz).1).1
  obtain ⟨v,r⟩ := start ⟨z,m⟩
  have t := makeLayer r a (show (sampleLayer q J s k f hc X u).Nonempty from ⟨z,hz⟩)
  have ok : ∀ y ∈ sampleLayer q J s k f hc X u, (ch y).IsPrimitive :=
    fun y hy => prim y (mem_filter.mp (mem_filter.mp hy).1).1
  refine ⟨t,fun _ hy _ hi => (sample_range (hc:=hc) (u:=u) r a hy hi).2,?_⟩
  refine (p t ok).2.2 _ ?_ t.ne
  intro y hy
  exact mem_filter.mpr ⟨hy,(mem_filter.mp (mem_filter.mp hy).1).2⟩

end
end GoldbachReview
