import Target


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

variable {q m : ℕ} [NeZero q] [NeZero m]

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
