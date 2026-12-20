import MajorWeighted

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.PrimeDistribution

variable {q a N s : ℕ} {x y X θ b A B P : ℝ}


lemma major_prefix_closed (yp : 0 ≤ y) (hy : y ≤ 2*X) (hq : 1 ≤ q)
    (a0 : a.Coprime q) : |psiAP y q a - y/q.totient| ≤ majorDelta X q :=
  (abs_psiAP_sub_le_maxPsiAPError y hq a0).trans (maxPsiAPError_le_maximalPsiAPError yp hy hq)

/-- The strict left-hand limit of the prefix count. -/
def psiAPBefore (y : ℝ) (q a : ℕ) :=
  ∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n : ℕ => (n:ℝ) < y ∧ n ≡ a [MOD q]), Λ n

lemma major_prefix_constant (yp : 0 < y) (q a : ℕ) :
    ∀ᶠ t in 𝓝[<] y, psiAPBefore y q a = psiAP t q a := by
  have h : (⌈y⌉₊:ℝ)-1 < y := by linarith [Nat.ceil_lt_add_one yp.le]
  filter_upwards [(eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds yp).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t l p e
  change t < y at e
  unfold psiAPBefore psiAP
  refine sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [mem_filter,mem_Icc,Nat.le_floor_iff p.le,Nat.le_floor_iff yp.le]
  constructor
  · rintro ⟨⟨n1,_⟩,u,v⟩
    have j : ((n+1:ℕ):ℝ) ≤ ⌈y⌉₊ := Nat.cast_le.mpr (Nat.lt_ceil.mpr u)
    rw [Nat.cast_add,Nat.cast_one] at j
    exact ⟨⟨n1,by linarith⟩,v⟩
  · rintro ⟨⟨n1,u⟩,v⟩
    exact ⟨⟨n1,u.trans e.le⟩,u.trans_lt e,v⟩

theorem major_prefix_open (yp : 0 ≤ y) (hy : y ≤ 2*X) (hq : 1 ≤ q)
    (a0 : a.Coprime q) : |psiAPBefore y q a - y/q.totient| ≤ majorDelta X q := by
  rcases yp.eq_or_lt with e|p
  · subst y
    simpa [psiAPBefore,majorDelta] using major_delta_nonneg hy hq
  have m : Continuous (fun t : ℝ => |psiAPBefore y q a - t/q.totient|) := by fun_prop
  refine le_of_tendsto (m.continuousWithinAt (x:=y) (s:=Set.Iio y)) ?_
  filter_upwards [major_prefix_constant p q a,(eventually_gt_nhds p).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t e u h
  change t < y at h
  rw [e]
  exact major_prefix_closed u.le (h.le.trans hy) hq a0

end GoldbachReview
end
