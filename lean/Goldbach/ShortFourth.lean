import Convolution
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DivisorProblems.DivisorPowerMeans


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

open LixiangAnalyticNumberTheory.DivisorProblems

variable {q J : ℕ} {W : Finset (Sample q)} {p : Poly} {M C : ℝ}

/-- The square polynomial costs the third power of one logarithm. -/
theorem squareMass (a : Shape q 1 M p) (hm : 1 ≤ M) (hc : 0 ≤ C)
    (coeff : ∀ i ∈ p.I, ‖p.c i‖ ≤ C) :
    (∑ n ∈ (p.join p).I, ‖(p.join p).c n‖^2) ≤
      4*M^2*(1+log (4*M^2))^3*C^4 := by
  let N := ⌊4*M^2⌋₊
  have t : 1 ≤ 4*M^2 := by nlinarith
  have np : 1 ≤ N := Nat.le_floor (by push_cast; exact t)
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast np
  have up : (N:ℝ) ≤ 4*M^2 := Nat.floor_le (by positivity)
  have sub : (p.join p).I ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨x,y,_⟩ := (a.join a).bound n hn
    exact mem_Icc.mpr ⟨x, Nat.le_floor (y.trans_eq (by norm_num; ring))⟩
  calc
    _ ≤ ∑ n ∈ (p.join p).I, tau n^2*C^4 := by
      refine sum_le_sum fun n hn => ?_
      have h := Poly.coeff_join (p := p) (r := p) hc hc ((a.join a).bound n hn).1
        (fun i hi _ => coeff i hi) (fun i hi _ => coeff i hi)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
    _ ≤ ∑ n ∈ Icc 1 N, tau n^2*C^4 :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := sum_card_divisors_pow_le 2 N
      norm_num only [Nat.reducePow, Nat.reduceSub] at h
      refine h.trans ?_
      have hn := Real.log_nonneg n1
      have ml := Real.log_le_log (by linarith : 0 < (N:ℝ)) up
      gcongr

/-- Fixed-modulus fourth moment for arbitrary bounded coefficients in a
    dyadic interval. It covers the short factors and the dual prefix sums. -/
theorem shortFourth [NeZero q] (a : Shape q 1 M p) (hm : 1 ≤ M)
    (hc : 0 ≤ C) (coeff : ∀ i ∈ p.I, ‖p.c i‖ ≤ C)
    (hj : 1 ≤ J) (hw : Heights W J) :
    (∑ z ∈ W, ‖p.eval z‖^4) ≤
      128*C^4*(1+log (4*M^2))^3*M^2*((q:ℝ)*J+4*M^2) := by
  have s := (a.join a).support (by decide)
  have t : (2:ℝ)^(1+1:ℕ)*(M*M) = 4*M^2 := by ring
  rw [t] at s
  calc
    _ = ∑ z ∈ W, ‖(p.join p).eval z‖^2 := by
      refine sum_congr rfl fun z _ => ?_
      rw [Poly.eval_join a a, norm_mul]
      ring
    _ ≤ _ := ordinarySampling s hj hw (p.join p).c
    _ ≤ _ := (mul_le_mul_of_nonneg_left (squareMass a hm hc coeff)
      (by positivity : (0:ℝ) ≤ 32*((q:ℝ)*J+4*M^2))).trans_eq (by ring)

/-- A non-unit coefficient contributes zero. This permits restriction to
    the unit support before taking any products. -/
def Poly.unitsOnly (p : Poly) (q : ℕ) : Poly := ⟨p.I.filter (fun i => i.Coprime q), p.c⟩

lemma Poly.eval_unitsOnly (p : Poly) (z : Sample q) : (p.unitsOnly q).eval z = p.eval z := by
  unfold Poly.eval
  change (∑ n ∈ p.I.filter (fun i => i.Coprime q), p.c n * phase q n z) = _
  refine sum_subset (filter_subset _ _) ?_
  intro n hn ne
  have hu : ¬ IsUnit (n : ZMod q) := fun h =>
    ne (mem_filter.mpr ⟨hn, (ZMod.isUnit_iff_coprime n q).mp h⟩)
  simp [phase, wave, MulChar.map_nonunit _ hu]

/-- The retained part in §5 loses at most 16 on taking fourth powers. -/
lemma removeZeroFrequency {α : Type*} {T : Finset α} {d p₀ : α → ℂ} {B : ℝ}
    (kept : ∀ z ∈ T, 2*‖p₀ z‖ ≤ ‖d z‖)
    (fourth : (∑ z ∈ T, ‖d z - p₀ z‖^4) ≤ B) :
    (∑ z ∈ T, ‖d z‖^4) ≤ 16*B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left fourth (by norm_num : (0:ℝ) ≤ 16))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  have le : ‖d z‖ ≤ 2*‖d z - p₀ z‖ := by
    linarith [norm_sub_norm_le (d z) (p₀ z), kept z hz]
  exact (pow_le_pow_left₀ (norm_nonneg _) le 4).trans_eq (by ring)

end
end GoldbachReview
