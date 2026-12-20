import LayerBounds

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview

/- x = log X, n = ν x, h = log(fF), H = log(fJ), u = log U.
   k controls explicit logarithmic losses (log K), never treated as zero. -/

noncomputable def fee (p h u : ℝ) : ℝ := p + min (2*h) (h+u) + u/32

/-- The longer of the two individual-factor scale bounds is denoted c. -/
theorem smallCost {y h n u p c k : ℝ}
    (hy : y ≤ h+2*k) (sel : h+u ≤ n+2*y) (pi : p ≤ k+(c+k-y)/2) :
    fee p h u ≤ c/2 + 3*h/2 + n/4 + (n+h)/32 + 13*k/8 := by
  unfold fee
  linarith [min_le_left (2*h) (h+u), min_le_right (2*h) (h+u)]

theorem baseGaps :
    1 - (37/16 : ℝ) * (43/100) = 9/1600 ∧
    (43/100 : ℝ) - 3/7 = 1/700 ∧
    (1/5 : ℝ) + 3/5 + 1/8 + (1/2+2/5)/32 = 61/64 := by norm_num

theorem chooseLevel {θ : ℝ} (hθ : θ < 1/2) :
    ∃ ν σ : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧
      σ = min (3/64) (1-2*ν) / 2 ∧ 0 < σ := by
  have hm : max θ (2/5) < 1/2 := max_lt hθ (by norm_num)
  let ν := (max θ (2/5) + 1/2)/2
  refine ⟨ν, min (3/64) (1-2*ν) / 2, ?_, ?_, rfl, ?_⟩
  · unfold ν; linarith
  · unfold ν; linarith
  · apply half_pos
    exact lt_min (by norm_num) (by unfold ν; linarith)

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p m : ι → ℝ} {H h y r k x n u : ℝ}

/-- Logarithmic pressure of one layer. The two branches correspond to a
    summable fourth moment or a uniform saving in the sampling cost. -/
def controlled (s : Finset ι) (p : ι → ℝ) (r h u n k x saving : ℝ) : Prop :=
  2*r - h - u ≤ -n + 6*k ∨ ∀ i ∈ s, fee (p i) h u ≤ x - saving

theorem highConductor (T : Tests s p m H y r k)
    (w : (∑ i ∈ s, m i) ≤ x+k)
    (defU : u = 2*x - (∑ i ∈ s, m i) - ∑ i ∈ s, p i)
    (big : n ≤ h) (height : H ≤ x/2+k)
    (single : ∀ i ∈ s, p i ≤ k + (x/2+k-y)/2) :
    2*r - h - u ≤ -n + 6*k := by
  have E := jointLog T height single
  rcases le_max_iff.mp E with ea|eb <;> linarith [T.hk, T.rhi]

/-- A cardinality argument for the special case 3/7, as in Section 7.2. -/
theorem baseSplit (T : Tests s p m H y r k)
    (w : (∑ i ∈ s, m i) ≤ x+k)
    (defU : u = 2*x - (∑ i ∈ s, m i) - ∑ i ∈ s, p i)
    (height : H ≤ x/2+k) (band : H ≤ h+k)
    (single : ∀ i ∈ s, p i ≤ k + (x/2+k-y)/2)
    (lo : h < 43*x/100 → ∀ i ∈ s, p i ≤ k+(43*x/100+k-y)/2) :
    controlled s p r h u (43*x/100) k x (9*x/1600 - 2*k) := by
  rcases le_or_gt (43*x/100) h with high|low
  · exact Or.inl (highConductor T w defU high height single)
  rcases le_or_gt (43*x/100+2*y) (h+u) with ok|sel
  · exact Or.inl (by linarith [T.rhi, T.hk])
  right
  intro i hi
  have cost := smallCost (show y ≤ h+2*k by linarith [T.size]) sel.le (lo low i hi)
  linarith only [cost, low, T.hk]

/-- The two terms involving D in (20) cannot support an expensive selected layer. -/
theorem selectedBound (T : Tests s p m H y r k)
    (w : (∑ i ∈ s, m i) ≤ x+k)
    (defU : u = 2*x - (∑ i ∈ s, m i) - ∑ i ∈ s, p i)
    (band : H ≤ h+k) (hn : h < n) (gap : 20*k ≤ x-2*n)
    (single : ∀ i ∈ s, p i ≤ k+(H-y)/2) (sel : h+u < n+2*r) :
    r ≤ 2*n-2*h+12*k ∧ u ≤ 5*n-5*h+24*k := by
  have prod := productLog T single
  rw [← sub_le_iff_le_add'] at prod
  have rk : r ≤ 2*n-2*h+12*k := by
    rcases le_max_iff.mp prod with d|rem
    · linarith [T.hk]
    rcases le_max_iff.mp rem with d'|tiny <;> linarith [T.hk]
  exact ⟨rk, by linarith⟩

/-- The joint energy test (19) yields either a fourth moment saving
    or the cost bound (18). Here the losses are explicit in log coordinates. -/
theorem improvedSplit (T : Tests s p m H y r k)
    (w : (∑ i ∈ s, m i) ≤ x+k)
    (defU : u = 2*x - (∑ i ∈ s, m i) - ∑ i ∈ s, p i)
    (height : H ≤ x/2+k) (band : H ≤ h+k)
    (single : ∀ i ∈ s, p i ≤ k + (x/2+k-y)/2)
    (lo : h < 2*x/5 → ∀ i ∈ s, p i ≤ k+(2*x/5+k-y)/2)
    (mid : 2*x/5 ≤ h → ∀ i ∈ s, p i ≤ k+(H-y)/2)
    (gap : 20*k ≤ x-2*n) (loss : 4*k ≤ 3*x/64) :
    controlled s p r h u n k x (min (3*x/64) (x-2*n)/2) := by
  rcases le_or_gt n h with high|low
  · exact Or.inl (highConductor T w defU high height single)
  rcases le_or_gt (n+2*r) (h+u) with ok|sel
  · exact Or.inl (by linarith [T.hk])
  right
  intro i hi
  unfold fee
  have f := min_le_left (2*h) (h+u)
  have g := min_le_right (2*h) (h+u)
  rcases lt_or_ge h (2*x/5) with lil|med
  · have cost := smallCost (show y ≤ h+2*k by linarith [T.size])
      (show h+u ≤ n+2*y by linarith [T.rhi]) (lo lil i hi)
    unfold fee at cost
    linarith only [cost, loss, gap, lil, T.hk, min_le_left (3*x/64) (x-2*n)]
  · obtain ⟨r₀,u₀⟩ := selectedBound T w defU band low gap (mid med) sel
    linarith [T.rhi, T.hk, mid med i hi, min_le_right (3*x/64) (x-2*n)]

end GoldbachReview
