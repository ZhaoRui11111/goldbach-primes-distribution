import PrimitiveDual
import PrefixFourth


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

variable {α : Type*}

/-- A common test of the fourth moment on a finite set. -/
def fourthMass (W : Finset α) (f : α → ℂ) := ∑ z ∈ W, ‖f z‖^4

lemma fourth_add (a b : ℂ) : ‖a+b‖^4 ≤ 8*(‖a‖^4+‖b‖^4) := by
  simpa only [sub_neg_eq_add,norm_neg] using fourth_sub a (-b)

lemma fourth_pair (W : Finset α) (f g : α → ℂ) {P Q : ℝ}
    (h : fourthMass W f ≤ P) (k : fourthMass W g ≤ Q) :
    fourthMass W (fun z => f z + g z) ≤ 8*(P+Q) := by
  unfold fourthMass at *
  refine (sum_le_sum fun z _ => fourth_add (f z) (g z)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add h k) (by norm_num)

variable {q J R : ℕ} [NeZero q] {W : Finset (Sample q)}

/-- Summation by parts on a positive dyadic interval. The difference
    term is charged R times, each with coefficient at most D/R. -/
theorem abelFourth (hR : 1 ≤ R) (hj : 1 ≤ J) (hw : Heights W J)
    (c : Sample q → ℕ → ℂ) {D : ℝ} (_hd : 0 ≤ D)
    (size : ∀ z ∈ W, ∀ n ∈ Ico R (2*R), ‖c z n‖ ≤ D)
    (step : ∀ z ∈ W, ∀ n ∈ Ico R (2*R-1), ‖c z (n+1) - c z n‖ ≤ D/R) :
    fourthMass W (fun z => ∑ n ∈ Ico R (2*R), c z n * conj (phase q n z)) ≤
      16*D^4*prefixCost q J R := by
  let f (z : Sample q) := c z (R+(R-1)) * prefixSum q R R z
  let a (i : ℕ) (z : Sample q) := (c z (R+i+1)-c z (R+i)) * prefixSum q R (i+1) z
  have eq (z : Sample q) : (∑ n ∈ Ico R (2*R), c z n * conj (phase q n z)) =
      f z - ∑ i ∈ range (R-1), a i z := by
    rw [sum_Ico_eq_sum_range, show 2*R-R=R by omega]
    simpa only [smul_eq_mul, f, a, prefixSum, Nat.add_assoc] using
      sum_range_by_parts (fun i => c z (R+i)) (fun i => conj (phase q (R+i) z)) R
  have main : fourthMass W f ≤ D^4*prefixCost q J R :=
    fourth_product W _ _ (fun z hz => size z hz _ (mem_Ico.mpr (by omega)))
      (prefixFourth hR hj hw le_rfl)
  have inner (i : ℕ) (hi : i ∈ range (R-1)) :
      (∑ z ∈ W, ‖a i z‖^4) ≤ (D/R)^4*prefixCost q J R := by
    have ui := mem_range.mp hi
    exact fourth_product W _ _ (fun z hz => step z hz (R+i) (mem_Ico.mpr (by omega)))
      (prefixFourth (t := i+1) hR hj hw (by omega))
  have rem : fourthMass W (fun z => ∑ i ∈ range (R-1), a i z) ≤ D^4*prefixCost q J R := by
    have rp : 0 < (R:ℝ) := by exact_mod_cast hR
    have ph : 0 ≤ prefixCost q J R := le_trans
      (by positivity : 0 ≤ ∑ z ∈ W, ‖prefixSum q R R z‖^4) (prefixFourth hR hj hw le_rfl)
    refine (fourth_grid _ W a inner).trans ?_
    rw [card_range]
    have l : ((R-1:ℕ):ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
    calc
      _ ≤ (R:ℝ)^4*((D/R)^4*prefixCost q J R) := by gcongr
      _ = _ := by field_simp
  unfold fourthMass at *
  simp only [eq]
  refine (sum_le_sum fun z _ => fourth_sub (f z) (∑ i ∈ range (R-1), a i z)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add main rem) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
    (by ring)

def envelope (M H L R : ℝ) := L*M/(√H*(1+M*R/H)^2)

def bandCost (M H A : ℝ) := 16384*A^4*M^2*H

lemma shell_scaling {M H R : ℝ} (mp : 0 < M) (hp : 0 < H) (rp : 0 < R)
    (long : H ≤ M^2) :
    M^4*R^2*(H+R^2) ≤ 2*M^2*H^3*(1+M*R/H)^8 := by
  let b := 1+M*R/H
  have b1 : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have bp : 0 < b := by linarith
  have v : M*R ≤ H*b := by
    unfold b
    rw [mul_add, mul_div_cancel₀ _ hp.ne']
    linarith
  have sq := pow_le_pow_left₀ (by positivity) v 2
  rw [mul_pow,mul_pow] at sq
  have rr : R^2 ≤ H*b^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith [mul_le_mul_of_nonneg_right long (sq_nonneg R)]
  have hh : H+R^2 ≤ 2*H*b^2 := by
    have t := le_mul_of_one_le_right hp.le (one_le_pow₀ (n:=2) b1)
    linarith
  calc
    _ = M^2*(M^2*R^2)*(H+R^2) := by ring
    _ ≤ M^2*(H^2*b^2)*(2*H*b^2) := by gcongr
    _ = 2*M^2*H^3*b^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b1 (by decide : 4 ≤ 8)) (by positivity)

/-- With H=qU, the ordinary prefix estimate is used at height 2U. -/
theorem block_price {M A L : ℝ} {U : ℕ} (hu : 1 ≤ U) (hr : 1 ≤ R)
    (mp : 0 < M) (long : (q:ℝ)*U ≤ M^2) (loss : L^4 ≤ A)
    (lg : 1+log (4*(R:ℝ)^2) ≤ A) :
    16 * envelope M ((q:ℝ)*U) L R ^ 4 * prefixCost q (2*U) R ≤
      bandCost M ((q:ℝ)*U) A := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have up : 0 < (U:ℝ) := by exact_mod_cast hu
  have rp : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have a := (show 0 ≤ L^4 by positivity).trans loss
  have lp : 0 ≤ 1+log (4*(R:ℝ)^2) := by
    linarith [log_nonneg (show 1 ≤ 4*(R:ℝ)^2 by nlinarith)]
  let H := (q:ℝ)*U
  have hp : 0 < H := mul_pos qp up
  have sc := shell_scaling mp hp (by linarith : 0 < (R:ℝ)) long
  have e : envelope M H L R ^4 = L^4*M^4/(H^2*(1+M*R/H)^8) := by
    rw [envelope, div_pow, mul_pow, mul_pow, show (4:ℕ)=2*2 by rfl]
    rw [pow_mul (√H),sq_sqrt hp.le]
    ring
  rw [e,prefixCost]
  push_cast
  have t : (q:ℝ)*(2*U)+4*(R:ℝ)^2 ≤ 4*(H+(R:ℝ)^2) := by unfold H; nlinarith
  calc
    _ ≤ 16*(A*M^4/(H^2*(1+M*R/H)^8))*(128*A^3*R^2*(4*(H+(R:ℝ)^2))) := by gcongr
    _ = 8192*A^4*(M^4*(R:ℝ)^2*(H+(R:ℝ)^2))/(H^2*(1+M*R/H)^8) := by ring
    _ ≤ 8192*A^4*(2*M^2*H^3*(1+M*R/H)^8)/(H^2*(1+M*R/H)^8) := by gcongr
    _ = bandCost M H A := by
      have bp : 0 < 1+M*R/H := by positivity
      unfold bandCost
      field_simp
      ring

end
end GoldbachReview
