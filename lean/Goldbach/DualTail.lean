import DualBlock


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter

/-- Both inequalities involve only the Fourier transform of one real
    profile. There is no character sum or fourth moment in this input. -/
structure Oscillation (F : 𝓢(ℝ, ℂ)) (j s : ℤ) (q U : ℕ) (M L : ℝ) : Prop where
  size : ∀ n : ℕ, 1 ≤ n →
    √(q:ℝ) * ‖twisted F j s n‖ ≤ envelope M ((q:ℝ)*U) L n
  step : ∀ n : ℕ, 1 ≤ n →
    √(q:ℝ) * ‖twisted F j s (n+1) - twisted F j s n‖ ≤ envelope M ((q:ℝ)*U) L n / n

variable {q U R : ℕ} [NeZero q] {M H L : ℝ} {s : ℤ}
  {z : Sample q} {F : 𝓢(ℝ, ℂ)}

lemma envelope_anti (mp : 0 < M) (hp : 0 < H) (lp : 0 ≤ L) {r n : ℝ}
    (hr : 0 < r) (le : r ≤ n) :
    envelope M H L n ≤ envelope M H L r := by
  unfold envelope
  gcongr

lemma envelope_tail (mp : 0 < M) (hp : 0 < H) (lp : 0 ≤ L)
    (long : H ≤ M^2) {n : ℝ} (hn : 0 < n) :
    envelope M H L n ≤ L*H/n^2 := by
  have t := (sqrt_le_iff.mpr ⟨mp.le,long⟩ : √H ≤ M)
  have h : H ≤ √H*M := (sq_sqrt hp.le).symm.trans_le (by
    rw [sq]; exact mul_le_mul_of_nonneg_left t (by positivity))
  unfold envelope
  calc
    _ ≤ L*M/(√H*(M*n/H)^2) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by gcongr; linarith)
    _ ≤ _ := by
      have sp : 0 < √H := by positivity
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h lp]

lemma dual_bound (prim : (ch z).IsPrimitive) (o : Oscillation F z.2 s q U M L)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖dualCoeff z F s n‖ ≤ envelope M ((q:ℝ)*U) L n := by
  rw [dualCoeff,norm_mul]
  exact (mul_le_mul_of_nonneg_right (multiplier_norm prim s) (norm_nonneg _)).trans (o.size n hn)

lemma dual_step (prim : (ch z).IsPrimitive) (o : Oscillation F z.2 s q U M L)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖dualCoeff z F s (n+1) - dualCoeff z F s n‖ ≤ envelope M ((q:ℝ)*U) L n / n := by
  rw [dualCoeff,dualCoeff,← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_right (multiplier_norm prim s) (norm_nonneg _)).trans (o.step n hn)

lemma signed_bound (prim : (ch z).IsPrimitive) (o : Oscillation F z.2 s q U M L)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖mode z F (s*n)‖ ≤ envelope M ((q:ℝ)*U) L n := by
  rw [mode_signed prim,norm_mul,Complex.norm_conj]
  have t : ‖phase q n z‖ ≤ 1 := by
    simp only [phase,wave,norm_mul,norm_e,mul_one]
    exact norm_char_le_one ..
  exact (mul_le_of_le_one_right (norm_nonneg _) t).trans (dual_bound prim o hn)

lemma signed_summable (prim : (ch z).IsPrimitive) (hs : s ≠ 0) :
    Summable fun n : ℕ => mode z F (s*(n:ℤ)) := by
  refine (mode_summable (F:=F) prim).comp_injective (i := fun n : ℕ => s*(n:ℤ)) ?_
  exact fun _ _ h => Int.ofNat_injective (mul_left_cancel₀ hs h)

/-- Explicit tail estimate. A finite telescope is passed to the limit,
    with no absolute convergence assumptions on any interchanged family. -/
lemma inverse_square_tail {v : ℕ → ℂ} (hv : Summable v)
    {N : ℕ} (hn : 1 ≤ N) {B : ℝ} (hb : 0 ≤ B)
    (le : ∀ n : ℕ, 1 ≤ n → ‖v n‖ ≤ B/(n:ℝ)^2) :
    ‖∑' i : ℕ, v (i+N)‖ ≤ 2*B/N := by
  have su := (summable_nat_add_iff N).mpr hv
  refine le_of_tendsto su.hasSum.tendsto_sum_nat.norm (Eventually.of_forall fun m => ?_)
  have bound (m : ℕ) :
      (∑ i ∈ range m, ‖v (i+N)‖) ≤ 2*B/N - 2*B/(m+N:ℕ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have np : 1 ≤ (↑(m+N:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+N by omega)
      have diff : B/(↑(m+N:ℕ):ℝ)^2 ≤ 2*B/(↑(m+N:ℕ):ℝ)-2*B/(↑(m.succ+N:ℕ):ℝ) := by
        rw [Nat.succ_add,Nat.cast_succ]
        have np' : 0 < (↑(m+N:ℕ):ℝ) := by linarith
        field_simp
        nlinarith
      linarith only [ih, diff, le (m+N) (by omega)]
  exact (norm_sum_le ..).trans ((bound m).trans (sub_le_self _ (by positivity)))

lemma tail_small (prim : (ch z).IsPrimitive) (hs : s ≠ 0)
    (o : Oscillation F z.2 s q U M L) (mp : 0 < M) (lp : 0 ≤ L)
    (hu : 1 ≤ U) (long : (q:ℝ)*U ≤ M^2) {N : ℕ} (hn : q*U ≤ N) :
    ‖∑' i : ℕ, mode z F (s*↑(i+N:ℕ))‖ ≤ 2*L := by
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  have np : 1 ≤ N := (Nat.mul_pos qp hu).trans_le hn
  have hp : 0 < (q:ℝ)*U := by exact_mod_cast Nat.mul_pos qp hu
  have e : (q:ℝ)*U ≤ N := by exact_mod_cast hn
  refine (inverse_square_tail (signed_summable prim hs) np
    (mul_nonneg lp hp.le) (fun n h => (signed_bound prim o h).trans
      (envelope_tail mp hp lp long (by exact_mod_cast h)))).trans ?_
  rw [div_le_iff₀ (hp.trans_le e)]
  exact (le_of_eq (mul_assoc (2:ℝ) L ((q:ℝ)*U)).symm).trans
    (mul_le_mul_of_nonneg_left e (by positivity))

end
end GoldbachReview
