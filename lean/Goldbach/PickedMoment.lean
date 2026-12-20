import PickedSamples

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


def AllSources (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B δ θ ν σ K : ℝ) : Prop :=
  ∀ {q : ℕ} [NeZero q], (q:ℝ)*F ≤ X^(1/2:ℝ) →
    BoxOutcome q (windowHeight X F B) s k f hc X (q*F) δ θ ν σ K

def extras (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B : ℝ) :=
  (exceptions s k f hc (significant 1 (windowHeight X F B) s k f c X)).image toSource

omit [NeZero q] in
lemma from_window (x : 1 < X) (fp : 1 ≤ F) (m : q ≤ maxSource X F) :
    (q:ℝ)*F ≤ X^(1/2:ℝ) := by
  have y : 0 < F := by linarith
  have a : 0 < X := by linarith
  exact (le_div_iff₀ y).mp ((Nat.le_floor_iff (by positivity)).mp m)

set_option maxRecDepth 4000 in
lemma AllSources.include_picked (h : AllSources s k f hc X F B δ θ ν σ K)
    (x : 1 < X) (fp : 1 ≤ F) :
    picked s k f hc X F B σ ⊆ chosen s k f c X F B σ ∪ extras s k f hc X F B := by
  rintro ⟨⟨q,χ⟩,j⟩ m
  obtain ⟨w,l,i,t⟩ := mem_filter.mp m
  let inst : NeZero q := i
  let z : Sample q := (Additive.ofMul χ,j)
  obtain ⟨⟨_,b⟩,p,a⟩ := conductor_mem.mp w
  have big := from_window (q:=q) x fp b
  have r := h big
  have mz : z ∈ significant q (windowHeight X F B) s k f c X :=
    significant_iff.mpr ⟨a,p,l⟩
  change takes s k f hc X F σ z at t
  change toSource z ∈ _
  by_cases d : Dominated s k f hc z
  · have e : z ∈ exceptions s k f hc (significant q (windowHeight X F B) s k f c X) :=
      mem_filter.mpr ⟨mz,d⟩
    have one := (r.special z e).1
    subst q
    exact mem_union_right _ (mem_image_of_mem toSource e)
  · exact mem_union_left _ (r.transfer x fp big _ (t.resolve_left d)
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mz,d⟩,rfl⟩))

def pickLoss (X B K : ℝ) :=
  cellCount X * groupLoss X B + boxCost (logScale K X)^(31/16:ℝ) * heightCost

theorem picked_moment (h : AllSources s k f hc X F B δ θ ν σ K)
    (r : GroupSetup s k f c X F B η) (sp : 0 < σ) (fm : F ≤ X^(1/2:ℝ)) :
    (∑ z ∈ picked s k f hc X F B σ, ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) ≤
      pickLoss X B K := by
  have x : 1 < X := by linarith [r.x]
  let g := fun z => ‖sourceCoeff s k f c X z‖^(31/16:ℝ)
  let E := extras s k f hc X F B
  let A := chosen s k f c X F B σ
  have ge : ∀ z, 0 ≤ g z := fun _ => by unfold g; positivity
  have o := h (q:=1) (by simpa using fm)
  have t : (∑ z ∈ E, g z) ≤ boxCost (logScale K X)^(31/16:ℝ) * heightCost :=
    (sum_image_le_of_nonneg (fun z _ => ge z)).trans o.exceptional
  refine (sum_le_sum_of_subset_of_nonneg (h.include_picked x r.fp) (fun z _ _ => ge z)).trans ?_
  refine (le_add_of_nonneg_right (sum_nonneg (s:=A ∩ E) (f:=g) (fun z _ => ge z))).trans ?_
  rw [sum_union_inter]
  exact add_le_add (selected_moment r sp) t

end
end GoldbachReview
