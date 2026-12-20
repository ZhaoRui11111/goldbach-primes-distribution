import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview

/- Logs are natural logs of positive quantities, with no asymptotic notation.
   p i = log P_i, m i = log M_i. No sign assumption on either function. -/
variable {ι : Type*} [DecidableEq ι]

/-- Choose an inclusion-minimal crossing, avoiding any monotonicity assumption. -/
theorem crossing (s : Finset ι) (p : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hs : t < ∑ i ∈ s, p i) :
    ∃ a ⊆ s, ∃ i ∈ a, t < ∑ j ∈ a, p j ∧ ∑ j ∈ a.erase i, p j ≤ t := by
  let family := s.powerset.filter fun a => t < ∑ j ∈ a, p j
  have hn : family.Nonempty := ⟨s, by simp [family, hs]⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image family Finset.card hn
  obtain ⟨has, hlt⟩ := mem_filter.mp ha
  have hne : a.Nonempty := by
    by_contra hn'
    rw [not_nonempty_iff_eq_empty.mp hn', sum_empty] at hlt
    exact ht.not_gt hlt
  obtain ⟨i, hi⟩ := hne
  refine ⟨a, mem_powerset.mp has, i, hi, hlt, ?_⟩
  by_contra! h
  exact (card_erase_lt_of_mem hi).not_ge
    (hmin (a.erase i) (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans (erase_subset i a) (mem_powerset.mp has)), h⟩))

/-- A complement whose log weight exceeds twice t either splits into two
    crossings, or deleting any of three disjoint pieces leaves a crossing. -/
theorem excess (c : Finset ι) (p m : ι → ℝ) (t k r : ℝ)
    (ht : 0 ≤ t) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (single : ∀ i ∈ c, p i ≤ t)
    (test : ∀ a ⊆ c, t < ∑ i ∈ a, p i → (∑ i ∈ a, p i) ≤ k + (∑ i ∈ a, m i) - r)
    (big : 2*t < ∑ i ∈ c, p i) :
    (∑ i ∈ c, p i) ≤ (∑ i ∈ c, m i) + 2*k - 3*r/2 := by
  obtain ⟨a, ha, i, hi, hlt, hprev⟩ := crossing c p ht (by linarith)
  have hp := sum_sdiff_eq_sub (f := p) ha
  have hm := sum_sdiff_eq_sub (f := m) ha
  have first := test a ha hlt
  by_cases last : t < ∑ j ∈ c \ a, p j
  · have second := test (c \ a) sdiff_subset last
    linarith
  have compl (u : Finset ι) (hu : u ⊆ c) (small : (∑ j ∈ u, p j) ≤ t) :
      (∑ j ∈ c, p j) - (∑ j ∈ u, p j) ≤ k + ((∑ j ∈ c, m j) - (∑ j ∈ u, m j)) - r := by
    have aux := test (c \ u) sdiff_subset (by rw [sum_sdiff_eq_sub hu]; linarith)
    rwa [sum_sdiff_eq_sub hu, sum_sdiff_eq_sub hu] at aux
  have left := compl (a.erase i) (Subset.trans (erase_subset i a) ha) hprev
  have mid := compl {i} (singleton_subset_iff.mpr (ha hi)) (by simpa using single i (ha hi))
  simp only [sum_singleton] at mid
  linarith only [left, mid, first, add_sum_erase a p hi, add_sum_erase a m hi, hk]

/-- The logarithmic form of the arbitrary-subproduct tests (12). -/
structure Tests (s : Finset ι) (p m : ι → ℝ) (h y r k : ℝ) : Prop where
  hk : 0 ≤ k
  size : y ≤ h + k
  rlo : 0 ≤ r
  rhi : r ≤ y
  ordinary : ∀ a ⊆ s, (∑ i ∈ a, p i) ≤ k + max (h-y) ((∑ i ∈ a, m i)-y)
  joint : ∀ a ⊆ s, (∑ i ∈ a, p i) ≤ k + max ((h+y)/2-r) ((∑ i ∈ a, m i)-r)

variable {s : Finset ι} {p m : ι → ℝ} {h y r k : ℝ}

/-- (15) before multiplying by W and using asymptotics. -/
theorem jointLog (T : Tests s p m h y r k) {h₁ : ℝ} (hh : h ≤ h₁)
    (single : ∀ i ∈ s, p i ≤ k + (h₁-y)/2) :
    (∑ i ∈ s, p i) + y + r ≤ max (3*k+(3*h+h₁)/2) (2*k+∑ i ∈ s, m i) := by
  have hk := T.hk
  have sy := T.size
  have ry := T.rhi
  by_cases small : (∑ i ∈ s, p i) ≤ k+(h+y)/2-r
  · exact le_max_of_le_left (by linarith)
  obtain ⟨a, ha, i, hi, hlt, hprev⟩ := crossing s p
    (show 0 ≤ k+(h+y)/2-r by linarith) (lt_of_not_ge small)
  have hi' := single i (ha hi)
  have eq := add_sum_erase a p hi
  have U := T.joint a ha
  have V := T.ordinary (s \ a) sdiff_subset
  rw [sum_sdiff_eq_sub ha, sum_sdiff_eq_sub ha] at V
  rcases le_max_iff.mp (show (∑ j ∈ s, p j) - (∑ j ∈ a, p j) - k ≤ _ from
      sub_le_iff_le_add'.mpr V) with h₀|h₀
  · exact le_max_of_le_left (by linarith)
  · rcases le_max_iff.mp (sub_le_iff_le_add'.mpr U) with h₂|h₂
    · linarith
    · exact le_max_of_le_right (by linarith)

/-- Strengthened (20), with K ≥ 3 absorbing the numerical factor 6. -/
theorem productLog (T : Tests s p m h y r k)
    (single : ∀ i ∈ s, p i ≤ k + (h-y)/2) :
    (∑ i ∈ s, p i) + 2*r - (∑ i ∈ s, m i) ≤
    4*k + max (2*h-(∑ i ∈ s, m i)) (max (2*(2*h-(∑ i ∈ s, m i))/3) (-r/2)) := by
  have hk := T.hk
  have sy := T.size
  have ry := T.rhi
  have t0 : 0 ≤ k+(h+y)/2-r := by linarith
  have doneD (u : (∑ i ∈ s, p i) + 2*r ≤ 4*k+2*h) :
      (∑ i ∈ s, p i) + 2*r - (∑ i ∈ s, m i) ≤
      4*k + max (2*h-(∑ i ∈ s, m i)) (max (2*(2*h-(∑ i ∈ s, m i))/3) (-r/2)) := by
    rw [← sub_le_iff_le_add']
    exact le_max_of_le_left (by linarith)
  by_cases small : (∑ i ∈ s, p i) ≤ k+(h+y)/2-r
  · apply doneD; linarith
  obtain ⟨a, ha, i, hi, hlt, hprev⟩ := crossing s p t0 (lt_of_not_ge small)
  have hi' := single i (ha hi)
  have eq := add_sum_erase a p hi
  have len (u : Finset ι) (hu : u ⊆ s) (hb : k+(h+y)/2-r < ∑ j ∈ u, p j) :
      (∑ j ∈ u, p j) ≤ k + (∑ j ∈ u, m j) - r := by
    rcases le_max_iff.mp (sub_le_iff_le_add'.mpr (T.joint u hu)) with ha'|ha' <;> linarith
  have alen := len a ha hlt
  have hp := sum_sdiff_eq_sub (f := p) ha
  have hm := sum_sdiff_eq_sub (f := m) ha
  by_cases huge : 2*(k+(h+y)/2-r) < ∑ j ∈ s \ a, p j
  · have pay := excess (s \ a) p m _ k r t0 hk T.rlo
      (fun j hj => by have u := single j (sdiff_subset hj); linarith)
      (fun u hu => len u (Subset.trans hu sdiff_subset)) huge
    rw [← sub_le_iff_le_add']
    exact le_max_of_le_right (le_max_of_le_right (by linarith))
  have V := T.ordinary (s \ a) sdiff_subset
  rcases le_max_iff.mp (sub_le_iff_le_add'.mpr V) with h₀|h₀
  · apply doneD; linarith
  rcases le_max_iff.mp (sub_le_iff_le_add'.mpr (T.ordinary a ha)) with h₂|h₂
  · apply doneD; linarith
  rw [← sub_le_iff_le_add']
  apply le_max_of_le_right
  apply le_max_of_le_left
  linarith

end GoldbachReview
