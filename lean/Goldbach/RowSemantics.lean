import RowOutcome

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open MeasureTheory

theorem row_admissible_card (N q : ℕ) (ep : Even N) (qp : 0 < q) :
    (((range q).filter (admissible N q)).card : ℝ) = admissibleCount N q := by
  let _ : NeZero q := ⟨qp.ne'⟩
  have ha : admissible N 1 0 := by simp [admissible]
  have e := major_both_count (one_dvd q) ha ep
  have hv : admissibleCount N 1 = 1 := by simp [admissibleCount]
  rw [hv,div_one] at e
  have h (r : ZMod q) :
      admissible N q r.val ↔ r ∈ majorBoth (one_dvd q) 0 N := by
    have hu : r.val ≤ N + q := by have := r.val_lt; omega
    rw [admissible,majorBoth,mem_filter,major_lift_test,
      and_iff_right r.val_lt,and_iff_right (Subsingleton.elim (ZMod.castHom (one_dvd q) (ZMod 1) r) ((0:ℕ):ZMod 1))]
    have hv : (N+q-r.val).Coprime q ↔ ((N:ZMod q)-r).val.Coprime q := by
      rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub hu,Nat.cast_add,
        (ZMod.natCast_eq_zero_iff q q).mpr (dvd_refl q), add_zero,ZMod.natCast_zmod_val,
        ← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    rw [hv]
  refine Eq.trans ?_ e
  apply congrArg Nat.cast
  symm
  refine card_bij (fun r _ => r.val) ?_ ?_ ?_
  · exact fun r hr => mem_filter.mpr ⟨mem_range.mpr r.val_lt,(h r).mpr hr⟩
  · intro r _ s _ eq
    have hh := congrArg (fun n : ℕ => (n:ZMod q)) eq
    simp only [ZMod.natCast_zmod_val] at hh
    exact hh
  · intro a he
    obtain ⟨hl,ha'⟩ := mem_filter.mp he
    have t : (a:ZMod q).val = a := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hl)]
    exact ⟨a,(h a).mp (by rwa [t]),t⟩

theorem row_admissible_iff_unit (N q a : ℕ) (h : a < q) : admissible N q a ↔
    IsUnit ((a : ZMod q) * ((N:ZMod q)-a)) := by
  have hu : a ≤ N+q := by omega
  rw [admissible,and_iff_right h,(Commute.all _ _).isUnit_mul_iff,← ZMod.isUnit_iff_coprime,
    ← ZMod.isUnit_iff_coprime,Nat.cast_sub hu,Nat.cast_add,
    (ZMod.natCast_eq_zero_iff q q).mpr (dvd_refl q),add_zero]

theorem row_admissible_exists (N q : ℕ) (ep : Even N) (qp : 0 < q) :
    ∃ a, admissible N q a := by
  have hp : (0:ℝ) < ((range q).filter (admissible N q)).card :=
    (admissibleCount_pos ep qp).trans_eq (row_admissible_card N q ep qp).symm
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((range q).filter (admissible N q)).card
    by exact_mod_cast hp)
  exact ⟨a,(mem_filter.mp ha).2⟩

theorem row_rows_nonempty (X : ℝ) (hx : 2 ≤ X) : (rows X).Nonempty := by
  refine ⟨2*⌊X⌋₊,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,even_two_mul _⟩⟩
  · have t : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa)
    omega
  · apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ X by linarith)) (by norm_num)

theorem row_moduli_nonempty (X θ : ℝ) (hx : 1 ≤ X) (ht : 0 ≤ θ) : (moduli X θ).Nonempty :=
  ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using Real.one_le_rpow hx ht)⟩⟩

theorem row_overlap_finite (X : ℝ) (N : ℕ) (I J : Set ℝ) (hI : Window X I) (hJ : Window X J) :
    MeasurableSet (overlap N I J) ∧ volume (overlap N I J) < ⊤ := by
  obtain ⟨ho,hs⟩ := overlap_range (N:=N) hI hJ
  exact ⟨ho.measurableSet,(measure_mono (hs.trans Set.Ioo_subset_Icc_self)).trans_lt
    measure_Icc_lt_top⟩

theorem row_rows_iff (X : ℝ) (N : ℕ) (hx : 0 < X) :
    N ∈ rows X ↔ X < N ∧ (N:ℝ) ≤ 2*X ∧ Even N := by
  simp only [rows,mem_filter,mem_Ioc,Nat.floor_lt hx.le,
    Nat.le_floor_iff (by positivity : 0 ≤ 2*X), and_assoc]

theorem row_moduli_iff (X θ : ℝ) (q : ℕ) (hx : 0 < X) :
    q ∈ moduli X θ ↔ 1 ≤ q ∧ (q:ℝ) ≤ X^θ := by
  simp only [moduli,mem_Icc,Nat.le_floor_iff (by positivity : 0 ≤ X^θ)]

theorem row_manuscript_gain {A b : ℝ} (ha : 0 < A) :
    (rowLossExponent b:ℝ) + 2*(A+2) ≤ 10*(A+rowLossExponent b+10) := by
  linarith [Nat.cast_nonneg (α:=ℝ) (rowLossExponent b)]

theorem row_manuscript_power {A b P : ℝ} (ha : 0 < A) (hp : 4*(10*(A+rowLossExponent b+10)) < P) :
    (mainArcExponent b:ℝ) + (A+2) ≤ P/2 := by
  have he : mainArcExponent b ≤ 2 + rowLossExponent b := by
    unfold mainArcExponent rowLossExponent
    rw [pow_succ 2 ⌈b⌉₊]
    exact Nat.add_le_add_left
      ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans (Nat.le_add_right _ _)) _
  have h : (mainArcExponent b:ℝ) ≤ 2 + rowLossExponent b := by exact_mod_cast he
  linarith [Nat.cast_nonneg (α:=ℝ) (rowLossExponent b)]

end GoldbachReview
end
