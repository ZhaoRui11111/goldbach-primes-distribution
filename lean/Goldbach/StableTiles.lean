import CircleCuts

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


variable {X x y : ℝ} {p : ArcIndex} {i : ℕ}

/-- All changes of the first valid fraction and of its dyadic scale
    are confined to the same explicit set of cuts. -/
theorem tile_stable (xp : 1 < X) (hp : p ∈ arcList X) (hi : i ∈ range (depth X+1))
    (xy : x ≤ y) (no : ∀ z ∈ Set.Icc x y, z ∉ circleCuts X) :
    x ∈ scaleTile X p i ↔ y ∈ scaleTile X p i := by
  have test (a) (ha : a ∈ arcList X) (k) (hk : k ∈ range (depth X+3)) :=
    cut_test xy (f:=fun z => |arcOffsetX X a z|) (by unfold arcOffsetX; fun_prop)
      (v:=cutHeight X a k) (fun z hz h => no z hz (cut_mem xp ha hk h))
  have r (a) (ha : a ∈ arcList X) : x ∈ arcRegion X a ↔ y ∈ arcRegion X a := by
    have l : 0 < (a.1:ℝ) := Nat.cast_pos.mpr (arcList_iff.mp ha).1.1
    simpa [arcRegion,cutHeight,le_div_iff₀ l] using
      (test a ha 0 (mem_range.mpr (by omega))).1
  have f : x ∈ firstArc X p ↔ y ∈ firstArc X p := by
    rw [firstArc_iff,firstArc_iff,r p hp]
    exact and_congr_right fun _ =>
      ⟨fun a z hz w => a z hz ((r z hz).mpr w),fun a z hz w => a z hz ((r z hz).mp w)⟩
  have s (k : ℕ) (hk : k ≤ i+1) :
      (2:ℝ)^k ≤ max 1 |arcOffsetX X p x| ↔ (2:ℝ)^k ≤ max 1 |arcOffsetX X p y| := by
    have m := mem_range.mp hi
    have j := (test p hp (k+1) (mem_range.mpr (by omega))).2
    rw [le_max_iff,le_max_iff]
    exact or_congr_right (by simpa [cutHeight] using j)
  simp only [scaleTile,Set.mem_inter_iff,Set.mem_ofPred_eq,f,← not_le,
    s i (by omega),s (i+1) le_rfl]


end
end GoldbachReview
