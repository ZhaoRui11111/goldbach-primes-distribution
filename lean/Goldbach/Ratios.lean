import Moments

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview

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
end GoldbachReview
