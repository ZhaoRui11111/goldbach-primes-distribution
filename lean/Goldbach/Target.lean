import Singular


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

open Filter MeasureTheory

/-- The two real intervals may include either, both, or neither endpoint. -/
def Window (X : ℝ) (I : Set ℝ) : Prop :=
  I.OrdConnected ∧ I ⊆ Set.Ioc 0 (2*X)

def overlap (N : ℕ) (I I' : Set ℝ) : Set ℝ := I ∩ (fun t : ℝ => (N:ℝ)-t) ⁻¹' I'

def admissible (N q a : ℕ) : Prop :=
  a < q ∧ a.Coprime q ∧ (N+q-a).Coprime q

def primeWeight (N p : ℕ) : ℝ := log p * log (N-p : ℕ)

def repTwo (N q a : ℕ) (I I' : Set ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, if n.Prime ∧ (N-n).Prime ∧ Nat.ModEq q n a ∧
    (n:ℝ) ∈ I ∧ ((N-n:ℕ):ℝ) ∈ I' then primeWeight N n else 0

def repOne (N q a : ℕ) (I : Set ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, if n.Prime ∧ (N-n).Prime ∧ Nat.ModEq q n a ∧
    (n:ℝ) ∈ I then primeWeight N n else 0

def predicted (N q : ℕ) (I : Set ℝ) : ℝ :=
  singular N / admissibleCount N q * volume.real I

theorem rep_intersection (N q a : ℕ) (I I' : Set ℝ) :
    repTwo N q a I I' = repOne N q a (overlap N I I') := by
  refine sum_congr rfl fun n hn => ?_
  simp only [overlap, Set.mem_inter_iff, Set.mem_preimage,
    Nat.cast_sub (mem_Icc.mp hn).2]

lemma overlap_range {X : ℝ} {N : ℕ} {I I' : Set ℝ} (h : Window X I) (k : Window X I') :
    (overlap N I I').OrdConnected ∧ overlap N I I' ⊆ Set.Ioo 0 (N:ℝ) := by
  constructor
  · apply h.1.inter
    rw [Set.ordConnected_def]
    intro x hx y hy t ht
    exact k.1.out hy hx (show (N:ℝ)-t ∈ Set.Icc ((N:ℝ)-y) ((N:ℝ)-x)
      from ⟨sub_le_sub_left ht.2 _, sub_le_sub_left ht.1 _⟩)
  · intro t ht
    have a := (h.2 ht.1).1
    have b : 0 < (N:ℝ)-t := (k.2 ht.2).1
    exact ⟨a,sub_pos.mp b⟩

def twoErrors (X : ℝ) (N q : ℕ) (e : ℝ) : Prop :=
  ∀ a, admissible N q a → ∀ I I', Window X I → Window X I' →
    |repTwo N q a I I' - predicted N q (overlap N I I')| ≤ e

def oneErrors (_X : ℝ) (N q : ℕ) (e : ℝ) : Prop :=
  ∀ a, admissible N q a → ∀ I : Set ℝ, I.OrdConnected → I ⊆ Set.Ioo 0 (N:ℝ) →
    |repOne N q a I - predicted N q I| ≤ e

theorem intervals_iff {X e : ℝ} {N q : ℕ} (hn : (N:ℝ) ≤ 2*X) :
    twoErrors X N q e ↔ oneErrors X N q e := by
  have sub : Set.Ioo 0 (N:ℝ) ⊆ Set.Ioc 0 (2*X) := fun _ ht => ⟨ht.1, ht.2.le.trans hn⟩
  constructor
  · intro h a ha I u v
    have cut : overlap N I (Set.Ioo 0 (N:ℝ)) = I := by
      ext t
      refine ⟨fun ht => ht.1, fun ht => ⟨ht,?_⟩⟩
      obtain ⟨lo,hi⟩ := v ht
      exact ⟨sub_pos.mpr hi, sub_lt_self _ lo⟩
    have g := h a ha I (Set.Ioo 0 (N:ℝ)) ⟨u,v.trans sub⟩ ⟨Set.ordConnected_Ioo,sub⟩
    rwa [rep_intersection, cut] at g
  · intro h a ha I I' u v
    obtain ⟨conn,inside⟩ := overlap_range (N := N) u v
    rw [rep_intersection]
    exact h a ha _ conn inside

def rows (X : ℝ) := (Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even
def moduli (X θ : ℝ) := Icc 1 ⌊X^θ⌋₊
def rowError (X θ b : ℝ) (E : ℕ → ℕ → ℝ) (N : ℕ) :=
  ∑ q ∈ moduli X θ, (q.divisors.card:ℝ)^b * E N q

/-- E is a simultaneous majorant for each individual (N,q). This keeps
    the absolute value and both maxima inside the sum over moduli. -/
def rowEstimate (err : ℝ → ℕ → ℕ → ℝ → Prop) (X θ b B : ℝ) : Prop :=
  ∃ E : ℕ → ℕ → ℝ,
    (∀ N ∈ rows X, ∀ q ∈ moduli X θ, 0 ≤ E N q ∧ err X N q (E N q)) ∧
    (∑ N ∈ rows X, rowError X θ b E N ^ 2) ≤ X * B^2

def distribution (err : ℝ → ℕ → ℕ → ℝ → Prop) (θ : ℝ) : Prop :=
  ∀ A b : ℝ, 0 < A → 0 ≤ b → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop, 1 < X ∧ rowEstimate err X θ b (C*X/(log X)^A)

/- DistributionTheorem proves these two statements. The fixed exponent 3/7
   follows from the full range in ImprovedGoal by specialisation. -/
def BaseGoal : Prop := distribution twoErrors (3/7)
def ImprovedGoal : Prop := ∀ θ : ℝ, 0 < θ → θ < 1/2 → distribution twoErrors θ

lemma row_upper {X : ℝ} (hx : 1 < X) {N : ℕ} (h : N ∈ rows X) :
    (N:ℝ) ≤ 2*X := by
  have u := (mem_Ioc.mp (mem_filter.mp h).1).2
  exact (Nat.cast_le.mpr u).trans (Nat.floor_le (by linarith))

theorem rowEstimate_iff {X θ b B : ℝ} (hx : 1 < X) :
    rowEstimate twoErrors X θ b B ↔ rowEstimate oneErrors X θ b B := by
  constructor
  · rintro ⟨E,h,k⟩
    exact ⟨E,fun n hn q hq => ⟨(h n hn q hq).1,
      (intervals_iff (row_upper hx hn)).mp (h n hn q hq).2⟩,k⟩
  · rintro ⟨E,h,k⟩
    exact ⟨E,fun n hn q hq => ⟨(h n hn q hq).1,
      (intervals_iff (row_upper hx hn)).mpr (h n hn q hq).2⟩,k⟩

theorem distribution_iff (θ : ℝ) :
    distribution twoErrors θ ↔ distribution oneErrors θ := by
  constructor <;> intro t A b ha hb <;> obtain ⟨C,p,h⟩ := t A b ha hb <;> refine ⟨C,p,?_⟩
  · filter_upwards [h] with X hX using ⟨hX.1, (rowEstimate_iff hX.1).mp hX.2⟩
  · filter_upwards [h] with X hX using ⟨hX.1, (rowEstimate_iff hX.1).mpr hX.2⟩

theorem improved_implies_base (h : ImprovedGoal) : BaseGoal :=
  h (3/7) (by norm_num) (by norm_num)

end
end GoldbachReview
