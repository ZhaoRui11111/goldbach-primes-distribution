import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.SieveMethods.LargeSieve
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # 01　有限能量与分数矩

把四次能量改写为计数，并建立比值采样的矩界。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GoldbachReview

open Finset

section
open scoped ComplexConjugate Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### Energy -/

/-- For G = Additive (DirichletCharacter ℂ f) × ℤ, the two components
    record the character product and the integer sum of heights. -/
theorem energyTriple (W : Finset G) :
    W.addEnergy W = ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W,
      if a+b-c ∈ W then 1 else 0 := by
  rw [addEnergy_eq_card_filter, card_filter]
  simp only [sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp_rw [show ∀ d, a+b=c+d ↔ a+b-c=d from
    fun d => by rw [sub_eq_iff_eq_add, add_comm d c]]
  rw [sum_ite_eq]

theorem energyRange (W : Finset G) :
    W.card^2 ≤ W.addEnergy W ∧ W.addEnergy W ≤ W.card^3 := by
  refine ⟨le_addEnergy_self, ?_⟩
  rw [energyTriple]
  calc
    _ ≤ ∑ _a ∈ W, ∑ _b ∈ W, ∑ _c ∈ W, (1 : ℕ) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
      split <;> simp
    _ = _ := by simp; ring

/-- Pair multiplicities give exactly the energy used for the fourth moment. -/
theorem pairEnergy (W : Finset G) :
    W.addEnergy W =
    ∑ t ∈ W + W, ((W ×ˢ W).filter fun z => z.1 + z.2 = t).card^2 :=
  addEnergy_eq_sum_sq' W W

theorem massLower (W : Finset G) (A : G → ℂ) (V : ℝ)
    (large : ∀ z ∈ W, V^2 ≤ ‖A z‖^2) :
    V^2 * W.addEnergy W ≤ ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, ‖A (a+b-c)‖^2 := by
  rw [energyTriple]
  simp only [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  split
  · rename_i h; simpa using large _ h
  · simp

variable {β : Type*}

omit [DecidableEq G] in
/-- The Fourier transform of the triple product on the full group. -/
lemma tripleKernel (W : Finset G) (t : G → ℂ)
    (ht : ∀ a b c, t (a+b-c) = t a * t b * conj (t c)) :
    (∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, t (a+b-c)) =
      (∑ a ∈ W, t a)^2 * conj (∑ a ∈ W, t a) := by
  rw [sq, map_sum, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun c _ => ht a b c

/-- General finite form of (13). The frequency index can be a pair (n,n').
    The two expansion hypotheses are identities, not analytic estimates. -/
theorem cubicTransfer (W : Finset G) (I : Finset β) (A : G → ℂ)
    (B : β → ℂ) (t : β → G → ℂ) (V : ℝ)
    (large : ∀ z ∈ W, V^2 ≤ ‖A z‖^2)
    (expansion : ∀ z, ((‖A z‖^2 : ℝ) : ℂ) = ∑ i ∈ I, B i * t i z)
    (characters : ∀ i ∈ I, ∀ a b c, t i (a+b-c) = t i a * t i b * conj (t i c)) :
    V^2 * W.addEnergy W ≤ ∑ i ∈ I, ‖B i‖ * ‖∑ a ∈ W, t i a‖^3 := by
  refine (massLower W A V large).trans ?_
  let X := ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, ‖A (a+b-c)‖^2
  have xp : 0 ≤ X := by unfold X; positivity
  have ex : (X : ℂ) =
      ∑ i ∈ I, B i * ((∑ a ∈ W, t i a)^2 * conj (∑ a ∈ W, t i a)) := by
    unfold X
    simp only [Complex.ofReal_sum, expansion]
    calc
      _ = ∑ i ∈ I, ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, B i * t i (a+b-c) := by
        rw [sum_comm (s := I)]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm (s := I)]
        exact sum_congr rfl fun b _ => sum_comm
      _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        rw [← tripleKernel W (t i) (characters i hi)]
        simp only [mul_sum]
  change X ≤ _
  calc
    X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg xp]
    _ ≤ _ := by
      rw [ex]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]
      exact le_of_eq (by ring)

/-- Explicit specialization: coefficients and phases of the original
    polynomial, with no expansion identity assumed of its square. -/
theorem cubicPolynomial (W : Finset G) (I : Finset β) (c : β → ℂ)
    (χ : β → G → ℂ) (V : ℝ)
    (large : ∀ z ∈ W, V^2 ≤ ‖∑ n ∈ I, c n * χ n z‖^2)
    (law : ∀ n ∈ I, ∀ a b d, χ n (a+b-d) = χ n a * χ n b * conj (χ n d)) :
    V^2 * W.addEnergy W ≤
      ∑ n ∈ I, ∑ m ∈ I, ‖c n‖ * ‖c m‖ * ‖∑ a ∈ W, χ n a * conj (χ m a)‖^3 := by
  let A := fun z => ∑ n ∈ I, c n * χ n z
  let B := fun nm : β × β => c nm.1 * conj (c nm.2)
  let t := fun (nm : β × β) z => χ nm.1 z * conj (χ nm.2 z)
  have ex (z : G) : ((‖A z‖^2 : ℝ) : ℂ) = ∑ i ∈ I ×ˢ I, B i * t i z := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold A
    rw [map_sum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    simp only [B,t,map_mul]
    ring
  have ch (i : β × β) (hi : i ∈ I ×ˢ I) (a b d : G) :
      t i (a+b-d) = t i a * t i b * conj (t i d) := by
    obtain ⟨hn,hm⟩ := mem_product.mp hi
    simp only [t, law _ hn, law _ hm, map_mul]
    ring
  have h := cubicTransfer W (I ×ˢ I) A B t V large ex ch
  simpa only [sum_product, B, t, norm_mul, Complex.norm_conj] using h

end

section

/-! ### LayerBounds -/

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

end

section

/-! ### Selection -/

/- x = log X, n = ν x, h = log(fF), H = log(fJ), u = log U.
   k controls explicit logarithmic losses (log K), never treated as zero. -/

noncomputable def fee (p h u : ℝ) : ℝ := p + min (2*h) (h+u) + u/32

/-- The longer of the two individual-factor scale bounds is denoted c. -/
theorem smallCost {y h n u p c k : ℝ}
    (hy : y ≤ h+2*k) (sel : h+u ≤ n+2*y) (pi : p ≤ k+(c+k-y)/2) :
    fee p h u ≤ c/2 + 3*h/2 + n/4 + (n+h)/32 + 13*k/8 := by
  unfold fee
  linarith [min_le_left (2*h) (h+u), min_le_right (2*h) (h+u)]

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

end

section
open Real
variable {ι : Type*}

/-! ### RealBounds -/

/-- Positive inputs and the two analytic subproduct estimates from (12).
    The scalar K absorbs all fixed constants. No conclusion is a field. -/
structure Layer (s : Finset ι) (P M : ι → ℝ) (H Y R K : ℝ) : Prop where
  posP : ∀ i ∈ s, 0 < P i
  posM : ∀ i ∈ s, 0 < M i
  posH : 0 < H
  posY : 0 < Y
  K3 : 3 ≤ K
  R1 : 1 ≤ R
  RY : R ≤ Y
  size : Y ≤ 3*H
  ordinary : ∀ a ⊆ s, (∏ i ∈ a, P i) ≤ K * max (H/Y) ((∏ i ∈ a, M i)/Y)
  joint : ∀ a ⊆ s, (∏ i ∈ a, P i) ≤ K * max (√(H*Y)/R) ((∏ i ∈ a, M i)/R)

variable {s : Finset ι} {P M : ι → ℝ} {H Y R K : ℝ}

lemma logMax {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (max a b) = max (log a) (log b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hb h)]

lemma Layer.kpos (T : Layer s P M H Y R K) : 0 < K := by linarith [T.K3]
lemma Layer.rpos (T : Layer s P M H Y R K) : 0 < R := by linarith [T.R1]

theorem Layer.toTests (T : Layer s P M H Y R K) :
    Tests s (fun i => log (P i)) (fun i => log (M i)) (log H) (log Y) (log R) (log K) := by
  have h := T.posH
  have y := T.posY
  have k := T.kpos
  have r := T.rpos
  refine ⟨log_nonneg (by linarith [T.K3]), ?_, log_nonneg T.R1, log_le_log r T.RY, ?_, ?_⟩
  · rw [← log_mul h.ne' k.ne']
    exact log_le_log y (T.size.trans (by nlinarith [T.K3]))
  · intro a ha
    have pa := prod_pos (s := a) (f := P) fun i hi => T.posP i (ha hi)
    have ma := prod_pos (s := a) (f := M) fun i hi => T.posM i (ha hi)
    have z := log_le_log pa (T.ordinary a ha)
    rw [log_mul k.ne' (by positivity), logMax (by positivity) (by positivity),
        log_div h.ne' y.ne', log_div ma.ne' y.ne',
        log_prod (fun i hi => (T.posP i (ha hi)).ne'),
        log_prod (fun i hi => (T.posM i (ha hi)).ne')] at z
    exact z
  · intro a ha
    have pa := prod_pos (s := a) (f := P) fun i hi => T.posP i (ha hi)
    have ma := prod_pos (s := a) (f := M) fun i hi => T.posM i (ha hi)
    have z := log_le_log pa (T.joint a ha)
    rw [log_mul k.ne' (by positivity), logMax (by positivity) (by positivity),
        log_div (by positivity) r.ne', log_div ma.ne' r.ne',
        log_sqrt (by positivity), log_mul h.ne' y.ne',
        log_prod (fun i hi => (T.posP i (ha hi)).ne'),
        log_prod (fun i hi => (T.posM i (ha hi)).ne')] at z
    exact z

lemma Layer.singleLogs (T : Layer s P M H Y R K) {H₁ : ℝ} (h₁ : 0 < H₁)
    (single : ∀ i ∈ s, P i ≤ K * √(H₁/Y)) :
    ∀ i ∈ s, log (P i) ≤ log K + (log H₁-log Y)/2 := by
  intro i hi
  have y := T.posY
  have z := log_le_log (T.posP i hi) (single i hi)
  rwa [log_mul T.kpos.ne' (by positivity), log_sqrt (by positivity),
        log_div h₁.ne' y.ne'] at z

variable [DecidableEq ι]

end

section
open scoped Pointwise
open Real
variable {G α : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### Moments -/

/-- Bessel bound for arbitrary coefficient vectors, only on a specified support.
    In (14) the two supports have heights at most J and 2J respectively. -/
def Sampling (I : Finset α) (t : α → G → ℂ) (W : Finset G) (B : ℝ) : Prop :=
  ∀ c : G → ℂ, (∑ i ∈ I, ‖∑ a ∈ W, c a * t i a‖^2) ≤ B * ∑ a ∈ W, ‖c a‖^2

omit [AddCommGroup G] [DecidableEq G] in
theorem secondMoment {I : Finset α} {t : α → G → ℂ} {W : Finset G} {B : ℝ}
    (hs : Sampling I t W B) :
    (∑ i ∈ I, ‖∑ a ∈ W, t i a‖^2) ≤ B * (W.card : ℝ) := by
  simpa using hs (fun _ => 1)

theorem fourthMoment {I : Finset α} {t : α → G → ℂ} {W : Finset G} {B : ℝ}
    (hs : Sampling I t (W + W) B)
    (mul : ∀ i ∈ I, ∀ a b, t i (a+b) = t i a * t i b) :
    (∑ i ∈ I, ‖∑ a ∈ W, t i a‖^4) ≤ B * (W.addEnergy W : ℝ) := by
  let count (z : G) := ((W ×ˢ W).filter fun ab => ab.1+ab.2=z).card
  have hf : ∀ ab ∈ W ×ˢ W, (fun ab : G × G => ab.1 + ab.2) ab ∈ W + W := by
    intro ab hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact mem_add.mpr ⟨_,ha,_,hb,rfl⟩
  have eq (i : α) (hi : i ∈ I) :
      (∑ a ∈ W, t i a)^2 = ∑ z ∈ W + W, (count z : ℂ) * t i z := by
    have h := sum_fiberwise_of_maps_to hf (fun ab => t i (ab.1+ab.2))
    rw [sq, sum_mul_sum, ← sum_product' W W (fun a b => t i a * t i b)]
    simp_rw [← mul i hi]
    rw [← h]
    apply sum_congr rfl
    intro z _
    calc
      _ = ∑ _ab ∈ (W ×ˢ W).filter (fun ab => ab.1 + ab.2 = z), t i z := by
        refine sum_congr rfl fun ab hab => ?_
        rw [(mem_filter.mp hab).2]
      _ = _ := by simp [count]
  have hE : (W.addEnergy W : ℝ) = ∑ z ∈ W + W, ‖(count z : ℂ)‖^2 := by
    rw [pairEnergy]
    simp [count]
  rw [hE]
  refine le_trans (le_of_eq ?_) (hs (fun z => (count z : ℂ)))
  refine sum_congr rfl fun i hi => ?_
  rw [← eq i hi, norm_pow]
  ring

/-- Cubic estimate in one ratio shell. E = Y R² is exact. -/
theorem shellCubic (I : Finset α) (t : α → ℝ) {D H L Y R : ℝ}
    (hd : 0 < D) (hh : 0 < H) (hl : 1 ≤ L) (hy : 0 < Y) (hr : 0 < R)
    (ht : ∀ a ∈ I, 0 ≤ t a)
    (triv : (∑ a ∈ I, (t a)^2) ≤ D^2*Y^2)
    (second : (∑ a ∈ I, (t a)^2) ≤ L*(H+D^2)*Y)
    (fourth : (∑ a ∈ I, (t a)^4) ≤ L*(H+D^2)*(Y*R^2)) :
    (∑ a ∈ I, (t a)^3) ≤ 2*L*D*Y*R*max (√(H*Y)) D := by
  have hL : 0 < L := by linarith
  have cs := sum_mul_sq_le_sq_mul_sq I t (fun a => (t a)^2)
  simp_rw [show ∀ z : ℝ, z * z^2 = z^3 from fun z => by ring,
    show ∀ z : ℝ, (z^2)^2 = z^4 from fun z => by ring] at cs
  have nonneg : 0 ≤ ∑ a ∈ I, (t a)^3 := sum_nonneg fun i hi => pow_nonneg (ht i hi) _
  rcases le_total (D^2) H with small | big
  · refine le_trans (b := 2*L*D*Y*R*√(H*Y)) ?_ (by gcongr; exact le_max_left _ _)
    apply (sq_le_sq₀ nonneg (by positivity)).mp
    have est : L*(H+D^2) ≤ (2*L)^2*H := by
      calc
        _ ≤ L*(H+H) := by gcongr
        _ = (2*L)*H := by ring
        _ ≤ _ := by gcongr; nlinarith
    refine cs.trans ?_
    calc
      _ ≤ (D^2*Y^2)*((2*L)^2*H*(Y*R^2)) := by
        exact mul_le_mul triv (fourth.trans (mul_le_mul_of_nonneg_right est (by positivity)))
          (by positivity) (by positivity)
      _ = _ := by rw [mul_pow _ (√(H*Y)), sq_sqrt (by positivity)]; ring
  · refine le_trans (b := 2*L*D*Y*R*D) ?_ (by gcongr; exact le_max_right _ _)
    apply (sq_le_sq₀ nonneg (by positivity)).mp
    refine cs.trans ?_
    calc
      _ ≤ (L*(D^2+D^2)*Y)*(L*(D^2+D^2)*(Y*R^2)) := by
        apply mul_le_mul (second.trans (by gcongr)) (fourth.trans (by gcongr)) <;> positivity
      _ = _ := by ring

variable {β : Type*} [DecidableEq α]

/-- Parameters for a single block of *distinct* ratios. -/
structure Block (W : Finset G) (I : Finset α) (t : α → G → ℂ)
    (D H L : ℝ) : Prop where
  scale : 0 < D
  count : (I.card : ℝ) ≤ D^2
  unit : ∀ i ∈ I, ∀ a ∈ W, ‖t i a‖ ≤ 1
  mul : ∀ i ∈ I, ∀ a b, t i (a+b) = t i a * t i b
  one : Sampling I t W (L*(H+D^2))
  two : Sampling I t (W+W) (L*(H+D^2))

omit [DecidableEq α] in
theorem Block.estimate {W : Finset G} {I : Finset α} {t : α → G → ℂ}
    {D H L R : ℝ} (b : Block W I t D H L)
    (hn : W.Nonempty) (hh : 0 < H) (hl : 1 ≤ L) (hr : 0 < R)
    (e : (W.addEnergy W : ℝ) = (W.card : ℝ)*R^2) :
    (∑ i ∈ I, ‖∑ a ∈ W, t i a‖^3) ≤
      2*L*D*(W.card : ℝ)*R*max (√(H*W.card)) D := by
  have h4 := fourthMoment b.two b.mul
  rw [e] at h4
  have hy : 0 < (W.card : ℝ) := by exact_mod_cast hn.card_pos
  apply shellCubic I (fun i => ‖∑ a ∈ W, t i a‖) b.scale hh hl hy hr
    (fun _ _ => norm_nonneg _) _ (secondMoment b.one) h4
  calc
    _ ≤ ∑ _i ∈ I, (W.card : ℝ)^2 := by
      refine sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      simpa using (norm_sum_le_of_le W (b.unit i hi))
    _ ≤ D^2 * (W.card : ℝ)^2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right b.count (sq_nonneg _)

/-- Restore copies of a reduced ratio, with their coefficient weights. -/
theorem copies (J : Finset β) (I : Finset α) (red : β → α)
    (b : β → ℝ) (v : α → ℝ) (C : ℝ)
    (cover : ∀ j ∈ J, red j ∈ I)
    (mass : ∀ i ∈ I, (∑ j ∈ J with red j = i, b j) ≤ C)
    (pos : ∀ i ∈ I, 0 ≤ v i) :
    (∑ j ∈ J, b j * v (red j)) ≤ C * ∑ i ∈ I, v i := by
  rw [← sum_fiberwise_of_maps_to cover, mul_sum]
  apply sum_le_sum
  intro i hi
  refine le_trans (b := (∑ j ∈ J with red j = i, b j) * v i) ?_
    (mul_le_mul_of_nonneg_right (mass i hi) (pos i hi))
  rw [sum_mul]
  exact sum_le_sum fun j hj => by rw [(mem_filter.mp hj).2]

/-- Sum the blocks and divide by the energy. A is a coefficient/copy
    constant. The loss in the number of blocks is explicit. -/
theorem jointTest {δ : Type*} [DecidableEq δ]
    (W : Finset G) (J : Finset β) (T : Finset δ)
    (I : δ → Finset α) (red : β → α) (idx : β → δ)
    (t : α → G → ℂ) (b : β → ℝ) (D : δ → ℝ)
    {A L M H R V : ℝ}
    (hn : W.Nonempty) (hh : 0 < H) (hl : 1 ≤ L) (hr : 0 < R)
    (hm : 0 < M) (ha : 0 ≤ A)
    (e : (W.addEnergy W : ℝ) = (W.card : ℝ)*R^2)
    (cover : ∀ j ∈ J, idx j ∈ T)
    (inside : ∀ j ∈ J, red j ∈ I (idx j))
    (blocks : ∀ d ∈ T, Block W (I d) t (D d) H L)
    (sizes : ∀ d ∈ T, D d ≤ M)
    (mass : ∀ d ∈ T, ∀ i ∈ I d,
      (∑ j ∈ J with idx j = d ∧ red j = i, b j) ≤ A*M/D d)
    (lower : V^2 * (W.addEnergy W : ℝ) ≤
      ∑ j ∈ J, b j * ‖∑ a ∈ W, t (red j) a‖^3) :
    V^2 / M ≤ (T.card : ℝ)*(2*L*A) * max (√(H*W.card)/R) (M/R) := by
  have hL : 0 < L := by linarith
  have hy : 0 < (W.card : ℝ) := by exact_mod_cast hn.card_pos
  let Z := max (√(H*W.card)) M
  have bound (d : δ) (hd : d ∈ T) :
      (∑ j ∈ J with idx j = d, b j * ‖∑ a ∈ W, t (red j) a‖^3)
        ≤ (2*L*A)*M*W.card*R*Z := by
    have hD := (blocks d hd).scale
    have hb := (blocks d hd).estimate hn hh hl hr e
    have hcov : ∀ j ∈ J.filter (fun j => idx j = d), red j ∈ I d := by
      intro j hj
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      rw [← h2]
      exact inside j h1
    have hc := copies _ _ red b (fun i => ‖∑ a ∈ W, t i a‖^3) (A*M/D d) hcov
      (by intro i hi; rw [filter_filter]; exact mass d hd i hi) (by intros; positivity)
    refine hc.trans ?_
    have hmax : max (√(H*W.card)) (D d) ≤ Z := max_le_max le_rfl (sizes d hd)
    calc
      _ ≤ (A*M/D d) * (2*L*D d*(W.card : ℝ)*R*Z) := by
        exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hmax
          (by positivity))) (by positivity)
      _ = _ := by field_simp
  have main := lower
  rw [← sum_fiberwise_of_maps_to cover, e] at main
  have pay := main.trans (sum_le_sum bound)
  rw [sum_const, nsmul_eq_mul] at pay
  have hz : max (√(H*W.card)/R) (M/R) = Z/R := by
    unfold Z
    rcases le_total (√(H*W.card)) M with ht|ht
    · rw [max_eq_right ht, max_eq_right (div_le_div_of_nonneg_right ht hr.le)]
    · rw [max_eq_left ht, max_eq_left (div_le_div_of_nonneg_right ht hr.le)]
  rw [hz]
  apply (mul_le_mul_iff_left₀ (show 0 < M*(W.card : ℝ)*R^2 by positivity)).mp
  convert pay using 1 <;> field_simp

end

section

/-! ### Ratios -/

/-- Every positive pair representing a reduced fraction is an integral copy.
    This works before imposing the extra unit restriction. -/
theorem reducedCopy {a b n m : ℕ} (ha : 0 < a) (co : a.Coprime b)
    (eq : n*b = m*a) :
    n = a*(n/a) ∧ m = b*(n/a) := by
  have hd : a ∣ n := co.dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_left _ _)
  obtain ⟨l, rfl⟩ := hd
  simp only [Nat.mul_div_cancel_left _ ha, true_and]
  apply Nat.eq_of_mul_eq_mul_right ha
  rw [← eq]
  ring

/-- Count all copies in one shell, bounding the denominator from below by D/2. -/
theorem copyCount (J : Finset (ℕ × ℕ)) {a b : ℕ} {D M : ℝ}
    (ha : 0 < a) (co : a.Coprime b)
    (hd : 0 < D) (hm : 0 < M) (height : D ≤ 2*(max a b : ℕ))
    (valid : ∀ z ∈ J, 0 < z.1 ∧ (max z.1 z.2 : ℕ) ≤ M ∧ z.1*b=z.2*a) :
    (J.card : ℝ) ≤ 2*M/D := by
  let g := fun z : ℕ × ℕ => z.1/a
  have hcopy (z) (hz : z ∈ J) := reducedCopy ha co (valid z hz).2.2
  have h : J.card ≤ (Ioc 0 ⌊2*M/D⌋₊).card := by
    apply card_le_card_of_injOn g
    · intro z hz
      obtain ⟨hz1, hz2, _⟩ := valid z hz
      obtain ⟨e1,e2⟩ := hcopy z hz
      change g z ∈ Ioc 0 _
      refine mem_Ioc.mpr ⟨?_, Nat.le_floor ((le_div_iff₀ hd).mpr ?_)⟩
      · by_contra! he
        have he' : z.1/a = 0 := Nat.eq_zero_of_le_zero he
        rw [he',mul_zero] at e1
        exact hz1.ne' e1
      · have hmz : g z * max a b = max z.1 z.2 := by
          rw [← Nat.mul_max_mul_left, mul_comm (g z) a, mul_comm (g z) b]
          exact congrArg₂ max e1.symm e2.symm
        have hr : (g z : ℝ) * (max a b : ℕ) ≤ M := by
          rw [← Nat.cast_mul, hmz]
          exact hz2
        linarith [mul_le_mul_of_nonneg_left height (Nat.cast_nonneg (α := ℝ) (g z))]
    · intro z hz w hw eq
      have hz' := hcopy z hz
      have hw' := hcopy w hw
      change z.1/a = w.1/a at eq
      rw [eq] at hz'
      exact Prod.ext (hz'.1.trans hw'.1.symm) (hz'.2.trans hw'.2.symm)
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem copyWeight (J : Finset (ℕ × ℕ)) (c : ℕ → ℂ) {a b : ℕ} {D M C : ℝ}
    (ha : 0 < a) (co : a.Coprime b)
    (hd : 0 < D) (hm : 0 < M) (height : D ≤ 2*(max a b : ℕ))
    (valid : ∀ z ∈ J, 0 < z.1 ∧ (max z.1 z.2 : ℕ) ≤ M ∧ z.1*b=z.2*a)
    (weights : ∀ z ∈ J, ‖c z.1‖ ≤ C ∧ ‖c z.2‖ ≤ C) :
    (∑ z ∈ J, ‖c z.1‖ * ‖c z.2‖) ≤ (2*C^2)*M/D := by
  calc
    _ ≤ ∑ _z ∈ J, C^2 := by
      apply sum_le_sum
      intro z hz
      obtain ⟨u,v⟩ := weights z hz
      rw [sq]
      exact mul_le_mul u v (norm_nonneg _) ((norm_nonneg _).trans u)
    _ ≤ 2*M/D * C^2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (copyCount J ha co hd hm height valid) (sq_nonneg _)
    _ = _ := by ring

/-- Spacing in log coordinates when the cross products differ by at least f. -/
theorem logGap {a b c d f D : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hf : 0 < f) (ad : a ≤ D) (dd : d ≤ D)
    (gap : f ≤ a*d - c*b) :
    f / (32*D^2) ≤ Real.log (a/b)/32 - Real.log (c/d)/32 := by
  have hD := ha.trans_le ad
  have hl := Real.log_le_sub_one_of_pos (show 0 < c*b/(a*d) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hc.ne' hb.ne',
      Real.log_mul ha.ne' hd.ne'] at hl
  have haux : f / D^2 ≤ 1 - c*b/(a*d) := by
    calc
      _ ≤ f/(a*d) := by
        rw [sq]
        exact div_le_div_of_nonneg_left hf.le (by positivity) (mul_le_mul ad dd hd.le hD.le)
      _ ≤ _ := by
        rw [← sub_nonneg]
        field_simp
        linarith
  rw [Real.log_div ha.ne' hb.ne', Real.log_div hc.ne' hd.ne']
  have he : f/(32*D^2) = (f/D^2)/32 := by ring
  rw [he]
  linarith

end

noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open scoped ComplexConjugate Pointwise Classical
variable {q : ℕ} [NeZero q]

/-! ### Hybrid -/

abbrev Sample (q : ℕ) := Additive (DirichletCharacter ℂ q) × ℤ

def ch (z : Sample q) : DirichletCharacter ℂ q := z.1.toMul

def wave (u : ZMod q) (x : ℝ) (z : Sample q) : ℂ :=
  ch z u * e (x*z.2)

omit [NeZero q] in
lemma wave_add (u : ZMod q) (x : ℝ) (a b : Sample q) :
    wave u x (a+b) = wave u x a * wave u x b := by
  have he : ch (a+b) = ch a * ch b := rfl
  simp only [wave, he, MulChar.mul_apply, Prod.snd_add, Int.cast_add, mul_add, e_add]
  ring

omit [NeZero q] in
lemma wave_triple (u : ZMod q) (x : ℝ) (a b d : Sample q) :
    wave u x (a+b-d) = wave u x a * wave u x b * conj (wave u x d) := by
  rw [sub_eq_add_neg, wave_add, wave_add]
  have he : ch (-d) = (ch d)⁻¹ := rfl
  simp only [wave, he, Prod.snd_neg, Int.cast_neg, mul_neg, e_neg, ← star_char_apply,
    Complex.star_def, map_mul]

/-- Orthogonality for a sparse character list at any one height. -/
lemma orthogonal (W : Finset (Sample q)) (c : Sample q → ℂ)
    (inj : Set.InjOn ch (W : Set (Sample q))) :
    (∑ u : ZMod q, ‖∑ z ∈ W, c z * ch z u‖^2) =
      (q.totient : ℝ) * ∑ z ∈ W, ‖c z‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [sum_comm]
  have pe (w : Sample q) :
      (∑ u : ZMod q, c z * ch z u * (conj (c w) * conj (ch w u))) =
        c z * conj (c w) * (if ch z = ch w then (q.totient : ℂ) else 0) := by
    rw [← sum_zmod_mul_conj_eq (ch z) (ch w), mul_sum]
    apply sum_congr rfl
    intro u _
    rw [Complex.star_def]
    ring
  simp_rw [pe]
  rw [sum_eq_single z]
  · simp only [ite_true]; ring
  · intro w hw ne
    simp [show ch z ≠ ch w from fun h => ne (inj hw hz h.symm)]
  · exact fun h => False.elim (h hz)

def slot (J : ℕ) (z : Sample q) : ℕ := (z.2 + (J : ℤ) + 1).toNat

def Heights (W : Finset (Sample q)) (J : ℕ) : Prop :=
  ∀ z ∈ W, -(J : ℤ) ≤ z.2 ∧ z.2 ≤ J

omit [NeZero q] in
lemma Heights.range {W : Finset (Sample q)} {J : ℕ} (hw : Heights W J) :
    ∀ z ∈ W, slot J z ∈ Ioc 0 (2*J+1) := by
  intro z hz
  have h := hw z hz
  rw [mem_Ioc]
  unfold slot
  omega

omit [NeZero q] in
lemma Heights.double {W : Finset (Sample q)} {J : ℕ} (hw : Heights W J) :
    Heights (W+W) (2*J) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  have h₁ := hw a ha
  have h₂ := hw b hb
  rw [Prod.snd_add]
  omega

def coeff (W : Finset (Sample q)) (J : ℕ) (c : Sample q → ℂ) (u : ZMod q) (n : ℕ) : ℂ :=
  ∑ z ∈ W with slot J z = n, c z * ch z u

lemma coefficientMass {W : Finset (Sample q)} {J : ℕ} (hw : Heights W J)
    (c : Sample q → ℂ) :
    (∑ u : ZMod q, ∑ n ∈ Ioc 0 (2*J+1), ‖coeff W J c u n‖^2) =
      (q.totient : ℝ) * ∑ z ∈ W, ‖c z‖^2 := by
  rw [sum_comm, ← sum_fiberwise_of_maps_to hw.range (fun z => ‖c z‖^2), mul_sum]
  refine sum_congr rfl fun n _ => orthogonal _ c ?_
  intro a ha b hb eq
  obtain ⟨ha',ea⟩ := mem_filter.mp ha
  obtain ⟨hb',eb⟩ := mem_filter.mp hb
  have h₁ := hw a ha'
  have h₂ := hw b hb'
  have ab : a.1 = b.1 := congrArg Additive.ofMul eq
  unfold slot at ea eb
  exact Prod.ext ab (by omega)

omit [NeZero q] in
lemma heightShift {W : Finset (Sample q)} {J : ℕ} (hw : Heights W J)
    (c : Sample q → ℂ) (u : ZMod q) (x : ℝ) :
    ‖trigPoly (coeff W J c u) 0 (2*J+1) x‖ =
    ‖∑ z ∈ W, c z * wave u x z‖ := by
  have eq : trigPoly (coeff W J c u) 0 (2*J+1) x =
      (∑ z ∈ W, c z * wave u x z) * e (x*((J:ℝ)+1)) := by
    unfold trigPoly coeff
    rw [zero_add, sum_mul, ← sum_fiberwise_of_maps_to hw.range]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_mul]
    apply sum_congr rfl
    intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    have hi := hw z hz'
    unfold slot at he
    have hcast : (n : ℤ) = z.2 + J + 1 := by omega
    have hn : (n : ℝ) = (z.2 : ℝ) + ((J : ℝ) + 1) := by
      rw [← Int.cast_natCast, hcast]
      push_cast
      ring
    rw [hn, mul_add, e_add, wave]
    ring
  rw [eq, norm_mul, norm_e, mul_one]

variable {α : Type*}
theorem mixedSampling (I : Finset α) (u : α → ZMod q) (x : α → ℝ)
    {W : Finset (Sample q)} {J : ℕ} (hw : Heights W J)
    {δ : ℝ} (spacing : ∀ r, WellSpacedModOne (I.filter fun i => u i = r) x δ) :
    Sampling I (fun i => wave (u i) (x i)) W
      ((2*J + δ⁻¹) * (q.totient : ℝ)) := by
  intro c
  rw [← sum_fiberwise I u, mul_assoc, ← coefficientMass hw, mul_sum]
  apply sum_le_sum
  intro r _
  have h := analytic_large_sieve _ x (spacing r) (coeff W J c r) 0
    (show 1 ≤ 2*J+1 by omega)
  rw [zero_add] at h
  push_cast at h
  rw [add_sub_cancel_right] at h
  convert h using 1
  refine sum_congr rfl fun i hi => ?_
  simp only [heightShift hw, (mem_filter.mp hi).2]

def sep (q : ℕ) (D : ℝ) : ℝ := (1 + 32*D^2/q)⁻¹

def angle (z : ℕ × ℕ) : ℝ := Real.log ((z.1 : ℝ)/z.2)/32

/-- A ratio block on one interval shorter than half a period. -/
structure RatioData (I : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ZMod q) (D : ℝ) : Prop where
  pos : 0 < D
  bounds : ∀ z ∈ I, 0 < z.1 ∧ 0 < z.2 ∧ (z.1 : ℝ) ≤ D ∧ (z.2 : ℝ) ≤ D
  reduced : ∀ z ∈ I, z.1.Coprime z.2
  residue : ∀ z ∈ I, (z.1 : ZMod q) = u z * (z.2 : ZMod q)
  narrow : ∀ z ∈ I, ∀ w ∈ I, |angle z - angle w| ≤ 1/2

variable {I : Finset (ℕ × ℕ)} {u : ℕ × ℕ → ZMod q} {D : ℝ}

omit [NeZero q] in
lemma RatioData.count (d : RatioData I u D) : (I.card : ℝ) ≤ D^2 := by
  have h : I ⊆ Ioc 0 ⌊D⌋₊ ×ˢ Ioc 0 ⌊D⌋₊ := by
    intro z hz
    obtain ⟨a,b,c,e'⟩ := d.bounds z hz
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨a,Nat.le_floor c⟩,mem_Ioc.mpr ⟨b,Nat.le_floor e'⟩⟩
  have hc := card_le_card h
  rw [card_product,Nat.card_Ioc,Nat.sub_zero,← sq] at hc
  exact (show (I.card : ℝ) ≤ (⌊D⌋₊ : ℝ)^2 by exact_mod_cast hc).trans
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le d.pos.le) _)

omit [NeZero q] in
lemma RatioData.distinct (d : RatioData I u D) {z w : ℕ × ℕ}
    (hz : z ∈ I) (hw : w ∈ I) (ne : z ≠ w) :
    z.1*w.2 ≠ w.1*z.2 := by
  intro h
  have eq := reducedCopy (d.bounds w hw).1 (d.reduced w hw)
    (n := z.1) (m := z.2) (h.trans (Nat.mul_comm _ _))
  have eq' := reducedCopy (d.bounds z hz).1 (d.reduced z hz)
    (n := w.1) (m := w.2) (h.symm.trans (Nat.mul_comm _ _))
  have a := Nat.le_of_dvd (d.bounds z hz).1 (show w.1 ∣ z.1 from ⟨_,eq.1⟩)
  have b := Nat.le_of_dvd (d.bounds w hw).1 (show z.1 ∣ w.1 from ⟨_,eq'.1⟩)
  have ab := le_antisymm b a
  rw [← ab] at h
  exact ne (Prod.ext ab (Nat.eq_of_mul_eq_mul_left (d.bounds z hz).1 h.symm))

lemma RatioData.directed (d : RatioData I u D) {z w : ℕ × ℕ}
    (hz : z ∈ I) (hw : w ∈ I) (same : u z = u w)
    (gt : w.1*z.2 < z.1*w.2) : sep q D ≤ angle z - angle w := by
  have modEq : ((z.1*w.2 : ℕ) : ZMod q) = ((w.1*z.2 : ℕ) : ZMod q) := by
    rw [Nat.cast_mul, Nat.cast_mul, d.residue z hz, d.residue w hw, same]
    ring
  have dvd : q ∣ z.1*w.2 - w.1*z.2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub gt.le, modEq, sub_self]
  have cross : (q : ℝ) ≤ (z.1 : ℝ)*w.2 - (w.1 : ℝ)*z.2 := by
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) dvd
    have h' : q + w.1*z.2 ≤ z.1*w.2 := by omega
    rw [le_sub_iff_add_le]
    exact_mod_cast h'
  obtain ⟨a,b,c,_⟩ := d.bounds z hz
  obtain ⟨a',b',_,e'⟩ := d.bounds w hw
  have qp : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have dp := d.pos
  apply le_trans _ (logGap (by exact_mod_cast a) (by exact_mod_cast b)
    (by exact_mod_cast a') (by exact_mod_cast b') qp c e' cross)
  unfold sep
  field_simp
  linarith

theorem RatioData.spaced (d : RatioData I u D) (r : ZMod q) :
    WellSpacedModOne (I.filter (fun i => u i = r)) angle (sep q D) := by
  have qp : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have dp := d.pos
  refine ⟨by unfold sep; positivity, ?_, ?_⟩
  · unfold sep
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  intro z hz w hw ne
  obtain ⟨hz',ez⟩ := mem_filter.mp hz
  obtain ⟨hw',ew⟩ := mem_filter.mp hw
  rw [distToInt_eq_abs_of_abs_le_half (d.narrow z hz' w hw')]
  rcases lt_or_gt_of_ne (d.distinct hz' hw' ne) with h|h
  · rw [abs_sub_comm]
    exact (d.directed hw' hz' (ew.trans ez.symm) h).trans (le_abs_self _)
  · exact (d.directed hz' hw' (ez.trans ew.symm) h).trans (le_abs_self _)

/-- This combines arithmetic spacing, character orthogonality and the
    one-dimensional large sieve into the concrete sampling bound in (14). -/
theorem RatioData.sample {J N : ℕ} {W : Finset (Sample q)}
    (d : RatioData I u D) (hj : 1 ≤ J) (hn : N ≤ 2*J) (hw : Heights W N) :
    Sampling I (fun i => wave (u i) (angle i)) W
      (32*((q : ℝ)*J+D^2)) := by
  intro c
  refine (mixedSampling I u angle hw d.spaced c).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have qp : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have j1 : (1 : ℝ) ≤ J := by exact_mod_cast hj
  have hN : (N : ℝ) ≤ 2*J := by exact_mod_cast hn
  unfold sep
  rw [inv_inv]
  have tq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  calc
    _ ≤ (2*(N:ℝ)+(1+32*D^2/q))*q := by gcongr
    _ = (2*(N:ℝ)+1)*q + 32*D^2 := by field_simp; ring
    _ ≤ _ := by nlinarith

theorem RatioData.block {J : ℕ} {W : Finset (Sample q)}
    (d : RatioData I u D) (hj : 1 ≤ J) (hw : Heights W J) :
    Block W I (fun i => wave (u i) (angle i)) D ((q:ℝ)*J) 32 := by
  refine ⟨d.pos,d.count,?_,fun _ _ => wave_add _ _,
    d.sample hj (by omega) hw, d.sample hj le_rfl hw.double⟩
  intro i _ a _
  simp only [wave, norm_mul, norm_e, mul_one]
  exact norm_char_le_one _ _

end

end GoldbachReview
