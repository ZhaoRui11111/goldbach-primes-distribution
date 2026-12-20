import G02Selection

/-! # 04　主定理的定义

从奇异乘积到逐模误差。先读 ImprovedGoal 与 distribution，再读表示区间的等价。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace GoldbachReview

open Finset
open Real
open scoped Classical

section

/-! ### Singular -/

def excluded (N p : ℕ) : ℝ := if p ∣ N then 1 else 2
def localDensity (N p : ℕ) : ℝ := 1 - excluded N p / p
def localFactor (N p : ℕ) : ℝ := localDensity N p / (1-1/(p:ℝ))^2
def singular (N : ℕ) : ℝ := ∏' p : Nat.Primes, localFactor N p.val
def admissibleCount (N q : ℕ) : ℝ := q * ∏ p ∈ q.primeFactors, localDensity N p

variable {N q p : ℕ}

lemma density_pos (even : Even N) (hp : p.Prime) : 0 < localDensity N p := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : 0 < (p:ℝ) := by linarith
  rw [localDensity, sub_pos, div_lt_iff₀ pp, one_mul, excluded]
  split
  · linarith
  · rename_i h
    have np : p ≠ 2 := fun e => h (e.symm ▸ even_iff_two_dvd.mp even)
    exact_mod_cast (show 2 < p by have := hp.two_le; omega)

theorem admissibleCount_pos (even : Even N) (hq : 0 < q) : 0 < admissibleCount N q := by
  apply mul_pos (by exact_mod_cast hq : 0 < (q:ℝ))
  exact prod_pos fun _ h => density_pos even (Nat.mem_primeFactors.mp h).1

lemma factor_deviation (N : ℕ) (hp : p.Prime) :
    localFactor N p - 1 =
      (if p ∣ N then (p:ℝ)-1 else -1)/((p:ℝ)-1)^2 := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : 0 < (p:ℝ) := by linarith
  have pd : 0 < (p:ℝ)-1 := by linarith
  unfold localFactor localDensity excluded
  rw [show 1-1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp]
  split <;> field_simp <;> ring

theorem singular_summable (hN : 0 < N) :
    Summable (fun p : Nat.Primes => ‖localFactor N p.val - 1‖) := by
  have h := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective
    Nat.Primes.coe_nat_injective
  refine Summable.of_norm_bounded (h.mul_left (4*(N:ℝ))) ?_
  rintro ⟨p,hp⟩
  change ‖‖localFactor N p - 1‖‖ ≤ 4*(N:ℝ)*(1/(p:ℝ)^2)
  rw [norm_norm, Real.norm_eq_abs, factor_deviation N hp, abs_div, abs_of_nonneg (sq_nonneg ((p:ℝ)-1))]
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : 0 < (p:ℝ) := by linarith
  have pd : 0 < (p:ℝ)-1 := by linarith
  have b : |if p ∣ N then (p:ℝ)-1 else -1| ≤ (N:ℝ) := by
    split
    · rename_i h
      rw [abs_of_pos pd]
      have : (p:ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN h
      linarith
    · rw [abs_neg,abs_one]
      exact_mod_cast hN
  refine (div_le_div_of_nonneg_right b (sq_nonneg _)).trans ?_
  have sq : (p:ℝ)^2 ≤ 4*((p:ℝ)-1)^2 := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left sq (show 0 ≤ (N:ℝ) by positivity)]

theorem singular_product (hN : 0 < N) :
    HasProd (fun p : Nat.Primes => localFactor N p.val) (singular N) := by
  have h := multipliable_one_add_of_summable (singular_summable hN)
  simp only [add_sub_cancel] at h
  exact h.hasProd

end

section
open Filter MeasureTheory

/-! ### Target -/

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

end

section
variable {q m : ℕ} [NeZero q] [NeZero m]

/-! ### UnitLifts -/

def unitFibre (d : q ∣ m) (a : (ZMod q)ˣ) :=
  univ.filter (fun r : (ZMod m)ˣ => ZMod.unitsMap d r = a)

omit [NeZero q] in
lemma same_unit_count (d : q ∣ m) (a b : (ZMod q)ˣ) :
    (unitFibre d a).card = (unitFibre d b).card := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d (b*a⁻¹)
  refine card_bij (fun r _ => u*r) ?_ (fun _ _ _ _ e => mul_left_cancel e) ?_
  · intro r hr
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [map_mul, hu, (mem_filter.mp hr).2, mul_assoc, inv_mul_cancel, mul_one]
  · intro r hr
    refine ⟨u⁻¹*r, mem_filter.mpr ⟨mem_univ _,?_⟩, mul_inv_cancel_left ..⟩
    rw [map_mul, map_inv, hu, (mem_filter.mp hr).2, mul_inv_rev, inv_inv,
      mul_assoc, inv_mul_cancel, mul_one]

/-- Exact fibre size. In §2 use m=q*s, so d is dvd_mul_right q s. -/
theorem unit_count (d : q ∣ m) (a : (ZMod q)ˣ) :
    (unitFibre d a).card * q.totient = m.totient := by
  calc
    _ = ∑ _ : (ZMod q)ˣ, (unitFibre d a).card := by
      rw [sum_const, card_univ, ZMod.card_units_eq_totient, smul_eq_mul, mul_comm]
    _ = ∑ b : (ZMod q)ˣ, (unitFibre d b).card :=
      sum_congr rfl fun b _ => same_unit_count d a b
    _ = _ := by
      unfold unitFibre
      rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ _ => mem_univ _),
        card_univ, ZMod.card_units_eq_totient]

/-- The corrected mass bound in the revised manuscript. Only the
    continuously replaced column is restricted to units. -/
theorem continuous_mass (d : q ∣ m) (a : (ZMod q)ˣ)
    (F : (ZMod m)ˣ → ℂ) {X : ℝ}
    (bound : ∀ r ∈ unitFibre d a, ‖F r‖ ≤ 2*X/(m.totient:ℝ)) :
    (∑ r ∈ unitFibre d a, ‖F r‖) ≤ 2*X/(q.totient:ℝ) := by
  have qp : 0 < (q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have mp : 0 < (m.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have ct : ((unitFibre d a).card:ℝ)*q.totient = m.totient := by
    exact_mod_cast unit_count d a
  calc
    _ ≤ ∑ _ ∈ unitFibre d a, 2*X/(m.totient:ℝ) := sum_le_sum bound
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
      nlinarith [congrArg (fun t : ℝ => t*2*X) ct]

/-- Product replacement is charged to the two original one-column masses. -/
theorem replace_columns {ι : Type*} (s : Finset ι) (A B a b : ι → ℂ)
    {D U V : ℝ} (d : 0 ≤ D)
    (e : ∀ i ∈ s, ‖A i-a i‖ ≤ D) (f : ∀ i ∈ s, ‖B i-b i‖ ≤ D)
    (u : (∑ i ∈ s, ‖B i‖) ≤ U) (v : (∑ i ∈ s, ‖a i‖) ≤ V) :
    ‖∑ i ∈ s, (A i*B i-a i*b i)‖ ≤ D*(U+V) := by
  calc
    _ ≤ ∑ i ∈ s, (D*‖B i‖+D*‖a i‖) := by
      refine norm_sum_le_of_le s fun i hi => ?_
      rw [show A i*B i-a i*b i = (A i-a i)*B i + (B i-b i)*a i by ring]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (e i hi) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (f i hi) (norm_nonneg _))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add u v) d

end

end GoldbachReview
end
