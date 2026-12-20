import BoxSelection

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


def kept (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X F B : ℝ) :=
  (fullWindow X F B).filter fun z => 1/X^2 ≤ ‖sourceCoeff s k f c X z‖

lemma kept_slice (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) :
    ((kept s k f c X F B).filter fun z => z.1.1 = q) =
      (significant q (windowHeight X F B) s k f c X).image toSource := by
  ext z
  constructor
  · rcases z with ⟨⟨n,χ⟩,j⟩
    intro hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    change n = q at e
    subst n
    obtain ⟨w,l⟩ := mem_filter.mp m
    obtain ⟨_,t,p⟩ := conductor_mem.mp w
    exact mem_image.mpr ⟨(Additive.ofMul χ,j),significant_iff.mpr ⟨p,t,l⟩,rfl⟩
  · intro hz
    obtain ⟨y,m,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨source_mem fp big m,(significant_iff.mp m).2.2⟩,rfl⟩

variable {T : Type*} [AddCommMonoid T]

lemma sum_kept (x : 1 < X) (fp : 1 ≤ F) (g : SourcePoint → T) :
    (∑ z ∈ kept s k f c X F B, g z) =
    ∑ i ∈ range (maxSource X F), ∑ z ∈ significant (i+1) (windowHeight X F B) s k f c X,
      g (toSource z) := by
  let a := fun z : SourcePoint => z.1.1-1
  have h : ∀ z ∈ kept s k f c X F B, a z ∈ range (maxSource X F) := by
    intro z hz
    have t := (conductor_mem.mp (mem_filter.mp hz).1).1
    unfold a
    exact mem_range.mpr (by omega)
  refine (sum_fiberwise_of_maps_to h g).symm.trans ?_
  refine sum_congr rfl fun i hi => ?_
  have b := from_window (q:=i+1) x fp (mem_range.mp hi)
  have e : ((kept s k f c X F B).filter fun z => a z = i) =
      ((kept s k f c X F B).filter fun z => z.1.1 = i+1) := by
    refine filter_congr fun z hz => ?_
    have p := (conductor_mem.mp (mem_filter.mp hz).1).1.1
    unfold a
    omega
  rw [e,kept_slice fp b,sum_image (toSource_injective _).injOn]

set_option maxRecDepth 4000 in
theorem AllSources.split (b : AllSources s k f hc X F B δ θ ν σ K)
    (x : 1 < X) (fp : 1 ≤ F) (g : SourcePoint → T) :
    (∑ z ∈ fullWindow X F B, g z) =
      (∑ z ∈ fullWindow X F B with ‖sourceCoeff s k f c X z‖ < 1/X^2, g z) +
      ((∑ z ∈ picked s k f hc X F B σ, g z) +
      ∑ i ∈ range (maxSource X F), ∑ u ∈ leftKeys s k X (((i+1:ℕ):ℝ)*F) σ,
        ∑ z ∈ sampleLayer (i+1) (windowHeight X F B) s k f hc X u, g (toSource z)) := by
  let d := fun z => ‖sourceCoeff s k f c X z‖ < 1/X^2
  have t := (sum_filter_add_sum_filter_not (fullWindow X F B) d g).symm
  simp only [d,not_lt] at t
  refine t.trans (congrArg (_ + ·) ?_)
  have eq : picked s k f hc X F B σ =
      (kept s k f c X F B).filter fun z => z ∈ picked s k f hc X F B σ := by
    symm
    ext z
    rw [mem_filter,and_iff_right_iff_imp]
    intro m
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.1⟩
  change (∑ z ∈ kept s k f c X F B, g z) = _
  rw [eq,sum_filter,sum_kept x fp,sum_kept x fp,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have big := from_window (q:=i+1) x fp (mem_range.mp hi)
  have m := (b big).split_picked fp big (fun z => g (toSource z))
  rw [sum_filter] at m
  exact m

end
end GoldbachReview
