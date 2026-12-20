import FejerWeights

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter
open LixiangAnalyticNumberTheory.SieveMethods (e)
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

def fejerIndices (R : ℕ) := Ioc 0 R

def fejerCore (R : ℕ) (x : ℝ) :=
  ‖harmonicSum (fejerIndices R) Nat.cast (fun _ => 1) x‖^2 / R

lemma fejerCore_nonneg (R : ℕ) (x : ℝ) : 0 ≤ fejerCore R x := by
  unfold fejerCore
  positivity

lemma fejerCore_cont (R : ℕ) : Continuous (fejerCore R) := by
  unfold fejerCore harmonicSum e
  fun_prop

lemma fejerCore_mass (rp : 1 ≤ R) :
    ∫ x in Set.Icc (-(1/2:ℝ)) (1/2), fejerCore R x = 1 := by
  have t := harmonic_parseval (fejerIndices R) (freq:=Nat.cast)
    (show Function.Injective (Nat.cast : ℕ → ℤ) from Nat.cast_injective) (fun _ => 1) (-(1/2))
  rw [show -(1/2:ℝ)+1 = 1/2 by norm_num] at t
  simp only [fejerIndices,norm_one,one_pow,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul,mul_one] at t
  unfold fejerCore fejerIndices
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ)≤1/2),
    intervalIntegral.integral_div,t,div_self (by positivity)]

open LixiangAnalyticNumberTheory.ExponentialSums (distToInt norm_sum_Ioc_e_le_inv_two_dist
  distToInt_pos_iff distToInt_neg distToInt_eq_min)

lemma fejer_dist (h : |x| ≤ 1/2) : distToInt x = |x| := by
  have t {y : ℝ} (a : 0 ≤ y) (b : y ≤ 1/2) : distToInt y = y := by
    rw [distToInt_eq_min,Int.fract_eq_self.mpr ⟨a,by linarith⟩,min_eq_left (by linarith)]
  rcases le_total 0 x with p|p
  · rw [abs_of_nonneg p] at h ⊢
    exact t p h
  · rw [abs_of_nonpos p] at h ⊢
    rw [← distToInt_neg]
    exact t (neg_nonneg.mpr p) h

lemma fejerCore_decay (R : ℕ) (p : 0 < |x|) (h : |x| ≤ 1/2) :
    fejerCore R x ≤ (1 / (2*|x|))^2 / R := by
  have l : 0 < distToInt x := by rwa [fejer_dist h]
  have v := norm_sum_Ioc_e_le_inv_two_dist x ((distToInt_pos_iff x).mp l) 0 R
  rw [zero_add,fejer_dist h] at v
  unfold fejerCore harmonicSum fejerIndices
  simp only [Int.cast_natCast,one_mul]
  rw [show (fun i : ℕ => e ((i:ℝ)*x)) = fun i : ℕ => e (x*i) from
    funext fun i => by rw [mul_comm]]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) v 2) (by positivity)

end
end GoldbachReview
