import CircleAtlas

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


variable {x X : ℝ} {p : ArcIndex} {i : ℕ}

def scaleTile (X : ℝ) (p : ArcIndex) (i : ℕ) := firstArc X p ∩
  {x | (2:ℝ)^i ≤ max 1 |arcOffsetX X p x| ∧ max 1 |arcOffsetX X p x| < (2:ℝ)^(i+1)}

lemma tile_measurable (X : ℝ) (p : ArcIndex) (i : ℕ) :
    MeasurableSet (scaleTile X p i) := by
  have m : Measurable (fun x => max 1 |arcOffsetX X p x|) := by unfold arcOffsetX; fun_prop
  exact (measurable_firstArc _ _).inter ((measurableSet_le measurable_const m).inter
    (measurableSet_lt m measurable_const))

lemma tile_size (hp : p ∈ arcList X) (t : x ∈ scaleTile X p i) :
    (p.1:ℝ)*2^i ≤ √X := by
  obtain ⟨⟨_,q⟩,_⟩ := arcList_iff.mp hp
  have l : |arcOffsetX X p x| * p.1 ≤ √X := (firstArc_iff.mp t.1).1
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right t.2.1 (Nat.cast_nonneg _)).trans ?_
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _),one_mul]
  exact max_le q l

lemma tile_bounds (t : x ∈ scaleTile X p i) :
    |arcOffsetX X p x| < 2 * (2:ℝ)^i ∧ (i ≠ 0 → (2:ℝ)^i ≤ |arcOffsetX X p x|) := by
  refine ⟨(le_max_right 1 _).trans_lt ?_,fun h => ?_⟩
  · rw [mul_comm,← pow_succ]
    exact t.2.2
  · exact (le_max_iff.mp t.2.1).resolve_left
      (not_le.mpr (one_lt_pow₀ (by norm_num : (1:ℝ)<2) h))

lemma tile_index (xp : 1 ≤ X) (hp : p ∈ arcList X) (t : x ∈ scaleTile X p i) :
    i ∈ range (depth X + 1) := by
  have a : 1 ≤ (p.1:ℝ) := by exact_mod_cast (arcList_iff.mp hp).1.1
  have b := (le_mul_of_one_le_left (by positivity) a).trans (tile_size hp t)
  have r : √X ≤ X := by rw [sqrt_eq_rpow]; exact rpow_le_self_of_one_le xp (by norm_num)
  apply mem_range.mpr
  by_contra! h
  have up : (2:ℝ)^depth X ≤ 2^i :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [depth_enough (by linarith : 0 < X)]

lemma tile_unique {z : ArcIndex} {k : ℕ} (xp : 1 ≤ X) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ arcList X) (t : x ∈ scaleTile X p i)
    (hz : z ∈ arcList X) (a : x ∈ scaleTile X z k) : z = p ∧ k = i := by
  have e := (unique_arc xp hx).unique ⟨hz,a.1⟩ ⟨hp,t.1⟩
  subst z
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy k i with l|b|r
  · exact False.elim ((t.2.1.trans_lt a.2.2).not_ge (pow_le_pow_right₀ (by norm_num) l))
  · exact b
  · exact False.elim ((a.2.1.trans_lt t.2.2).not_ge (pow_le_pow_right₀ (by norm_num) r))

theorem tile_cover (xp : 1 ≤ X) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ p ∈ arcList X, ∃ i ∈ range (depth X+1), x ∈ scaleTile X p i := by
  obtain ⟨p,⟨hp,t⟩,_⟩ := unique_arc xp hx
  let v := max 1 |arcOffsetX X p x|
  have vp : 1 ≤ v := le_max_left _ _
  have vn : 0 < ⌊v⌋₊ := (Nat.one_le_floor_iff _).mpr vp
  let i := Nat.log 2 ⌊v⌋₊
  have l : (2:ℝ)^i ≤ v := by
    refine le_trans ?_ (Nat.floor_le (zero_le_one.trans vp))
    exact_mod_cast Nat.pow_log_le_self 2 vn.ne'
  have u : v < (2:ℝ)^(i+1) := by
    have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊v⌋₊
    rw [Nat.floor_lt (zero_le_one.trans vp)] at b
    push_cast at b
    exact b
  have m : x ∈ scaleTile X p i := ⟨t,l,u⟩
  exact ⟨p,hp,i,tile_index xp hp m,m⟩

end
end GoldbachReview
