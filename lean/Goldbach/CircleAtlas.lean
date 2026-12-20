import CircleFraction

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


abbrev ArcIndex := ℕ × ℕ

def arcList (X : ℝ) :=
  (Icc 1 ⌊√X⌋₊ ×ˢ Icc 0 ⌊√X⌋₊).filter fun p => p.2 ≤ p.1 ∧ p.2.Coprime p.1

def arcOffsetX (X : ℝ) (p : ArcIndex) (x : ℝ) := X*(x-(p.2:ℝ)/p.1)
def arcRegion (X : ℝ) (p : ArcIndex) :=
  {x : ℝ | |arcOffsetX X p x| * p.1 ≤ √X}

variable {x X : ℝ} {p : ArcIndex}

lemma arcList_iff : p ∈ arcList X ↔
    (1 ≤ p.1 ∧ (p.1:ℝ) ≤ √X) ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1 := by
  simp only [arcList,mem_filter,mem_product,mem_Icc,Nat.le_floor_iff (sqrt_nonneg X)]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Nat.zero_le _,
    (Nat.cast_le.mpr h.2.1).trans h.1.2⟩,h.2⟩⟩

lemma arc_count (xp : 1 ≤ X) : ((arcList X).card:ℝ) ≤ 2*X := by
  have sp := one_le_sqrt.mpr xp
  refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
  rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.sub_zero]
  push_cast
  have l := Nat.floor_le (sqrt_nonneg X)
  exact (mul_le_mul l (by linarith : (⌊√X⌋₊:ℝ)+1 ≤ 2*√X)
    (by positivity) (sqrt_nonneg _)).trans_eq (by rw [← mul_assoc,mul_comm (√X) 2,
      mul_assoc,mul_self_sqrt (by linarith)])

lemma arc_cover (xp : 1 ≤ X) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ p ∈ arcList X, x ∈ arcRegion X p := by
  obtain ⟨r,l,h,t,m⟩ := arc_rational xp hx
  have e : (r:ℝ) = (r.num.natAbs:ℝ)/r.den := by
    have a : r.num = (r.num.natAbs:ℤ) := (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr l)).symm
    rw [Rat.cast_def]
    have z := congrArg (fun k : ℤ => (k:ℝ)) a
    simp only [Int.cast_natCast] at z
    rw [z]
  rw [e] at m
  have a : r.num.natAbs ≤ r.den := by
    have u : (r:ℝ) ≤ 1 := by exact_mod_cast h
    have hp := r.den_pos
    rw [e,div_le_iff₀ (by positivity),one_mul] at u
    exact_mod_cast u
  exact ⟨(r.den,r.num.natAbs),arcList_iff.mpr ⟨⟨r.den_pos,
    (Nat.le_floor_iff (sqrt_nonneg X)).mp t⟩,a,r.reduced⟩,m⟩

def firstArc (X : ℝ) (p : ArcIndex) :=
  arcRegion X p ∩ ⋂ z ∈ (arcList X).filter (fun z => Nat.pair z.1 z.2 < Nat.pair p.1 p.2),
    (arcRegion X z)ᶜ

lemma firstArc_iff : x ∈ firstArc X p ↔ x ∈ arcRegion X p ∧
    ∀ z ∈ arcList X, x ∈ arcRegion X z → Nat.pair p.1 p.2 ≤ Nat.pair z.1 z.2 := by
  simp only [firstArc,Set.mem_inter_iff,Set.mem_iInter,mem_filter,Set.mem_compl_iff]
  constructor
  · exact fun h => ⟨h.1,fun z hz a => le_of_not_gt fun l => h.2 z ⟨hz,l⟩ a⟩
  · exact fun h => ⟨h.1,fun z hz a => not_lt.mpr (h.2 z hz.1 a) hz.2⟩

theorem unique_arc (xp : 1 ≤ X) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃! p, p ∈ arcList X ∧ x ∈ firstArc X p := by
  let S := (arcList X).filter fun p => x ∈ arcRegion X p
  obtain ⟨y,hy,b⟩ := arc_cover xp hx
  obtain ⟨p,hp,m⟩ := exists_min_image S (fun z => Nat.pair z.1 z.2)
    ⟨y,mem_filter.mpr ⟨hy,b⟩⟩
  obtain ⟨hp,t⟩ := mem_filter.mp hp
  refine ⟨p,⟨hp,firstArc_iff.mpr ⟨t,fun z hz l => m z (mem_filter.mpr ⟨hz,l⟩)⟩⟩,?_⟩
  rintro z ⟨hz,a⟩
  obtain ⟨u,r⟩ := firstArc_iff.mp a
  have eq := le_antisymm (r p hp t) (m z (mem_filter.mpr ⟨hz,u⟩))
  simpa using congrArg Nat.unpair eq

lemma measurable_firstArc (X : ℝ) (p : ArcIndex) : MeasurableSet (firstArc X p) := by
  have h (z : ArcIndex) : MeasurableSet (arcRegion X z) :=
    measurableSet_le (by unfold arcOffsetX; fun_prop) measurable_const
  exact (h p).inter (MeasurableSet.biInter (countable_toSet _) fun z _ => (h z).compl)

end
end GoldbachReview
