import SelectionTransfer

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


def takes (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F σ : ℝ) (z : Sample q) :=
  Dominated s k f hc z ∨ qualifies s k (threshold X (keyOf s k f c X z)) (q*F) X σ

def picked (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B σ : ℝ) :=
  (fullWindow X F B).filter fun z =>
    1/X^2 ≤ ‖sourceCoeff s k f c X z‖ ∧
    ∃ _inst : NeZero z.1.1, takes (q:=z.1.1) s k f hc X F σ (Additive.ofMul z.1.2,z.2)

lemma picked_iff (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    {z : Sample q} (m : z ∈ significant q (windowHeight X F B) s k f c X) :
    toSource z ∈ picked s k f hc X F B σ ↔ takes s k f hc X F σ z := by
  refine ⟨fun p => ?_,fun p => mem_filter.mpr ⟨source_mem fp big m,
    (significant_iff.mp m).2.2,⟨show NeZero q from inferInstance,p⟩⟩⟩
  obtain ⟨i,t⟩ := (mem_filter.mp p).2.2
  exact t

lemma layer_iff (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) {u : Indices s}
    {z : Sample q} (m : z ∈ sampleLayer q (windowHeight X F B) s k f hc X u) :
    toSource z ∈ picked s k f hc X F B σ ↔ qualifies s k (threshold X u) (q*F) X σ := by
  obtain ⟨h,e⟩ := mem_filter.mp m
  obtain ⟨a,b⟩ := mem_filter.mp h
  rw [picked_iff fp big a,takes,or_iff_right b,e]

def leftKeys (s : Finset ℕ) (k : ℕ → ℕ) (X h σ : ℝ) :=
  (indexSet s (lastLevel X)).filter fun u => ¬ qualifies s k (threshold X u) h X σ

set_option maxRecDepth 4000 in
theorem BoxOutcome.split_picked (r : BoxOutcome q (windowHeight X F B) s k f hc X
    (q*F) δ θ ν σ K) (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    {T : Type*} [AddCommMonoid T] (g : Sample q → T) :
    (∑ z ∈ significant q (windowHeight X F B) s k f c X, g z) =
    (∑ z ∈ significant q (windowHeight X F B) s k f c X
      with toSource z ∈ picked s k f hc X F B σ, g z) +
    ∑ u ∈ leftKeys s k X (q*F) σ,
      ∑ z ∈ sampleLayer q (windowHeight X F B) s k f hc X u, g z := by
  let p := fun z : Sample q => toSource z ∈ picked s k f hc X F B σ
  let S := significant q (windowHeight X F B) s k f c X
  refine (sum_filter_add_sum_filter_not S p g).symm.trans (congrArg (_ + ·) ?_)
  rw [sum_filter,r.sum_split]
  have e : (∑ z ∈ exceptions s k f hc S, if ¬p z then g z else 0) = 0 := by
    refine sum_eq_zero fun z hz => ite_eq_right ?_
    obtain ⟨m,d⟩ := mem_filter.mp hz
    exact not_not.mpr ((picked_iff fp big m).mpr (Or.inl d))
  rw [e,zero_add,leftKeys,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [ite_sum_zero]
  exact sum_congr rfl fun z hz => by
    have h : p z ↔ qualifies s k (threshold X u) (q*F) X σ := layer_iff fp big hz
    simp only [h]

end
end GoldbachReview
