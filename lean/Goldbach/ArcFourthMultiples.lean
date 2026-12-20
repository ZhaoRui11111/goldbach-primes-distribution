import ArcFourthGauss
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.AdditiveNumberTheory.PageExceptionalWeights

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open Real
variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}


open LixiangAnalyticNumberTheory.AdditiveNumberTheory

theorem arc_cubic_sum (hf : 0 < f) (M : ℕ) :
    (∑ i ∈ range M, ((f:ℝ)/((f*(i+1):ℕ):ℝ))^3) ≤ heightCost := by
  have l := height_sum ((range M).image fun j : ℕ => (j:ℤ))
  have d : Function.Injective (fun j : ℕ => (j:ℤ)) := Nat.cast_injective
  rw [sum_image d.injOn] at l
  refine le_trans (sum_le_sum ?_) l
  intro i _
  have p : 0 < (f:ℝ) := by exact_mod_cast hf
  simp only [heightWeight,Int.cast_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) ]
  rw [show (f:ℝ)/((f:ℝ)*(i+1)) = 1/((i:ℝ)+1) by field_simp,div_pow,one_pow,add_comm (1:ℝ)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ (i:ℝ)+1) (by decide : (2:ℕ) ≤ 3))

lemma arc_denominator (xp : 1 < X) (fp : 1 ≤ F) (hq : 0 < q) (m : q ≤ maxSource X F) :
    ((q:ℝ)/q.totient)^3 ≤ (6*(1+log X))^3 := by
  have a : (q:ℝ) ≤ X :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) fp).trans
      ((from_window xp fp m).trans (rpow_le_self_of_one_le xp.le (by norm_num)))
  have b := log_le_log (Nat.cast_pos.mpr hq) a
  exact pow_le_pow_left₀ (by positivity)
    ((div_totient_le_six_mul_log hq).trans (by linarith)) _

def arcLoss (X H : ℝ) :=
  (6*(1+log X))^3 * heightCost * (1024^4*heightCost*H)

lemma arcLoss_nonneg (xp : 1 < X) (hp : 0 ≤ H) : 0 ≤ arcLoss X H := by
  have h := log_pos xp
  have a : 0 < heightCost := zero_lt_one.trans_le heightCost_one
  unfold arcLoss
  positivity

theorem arc_multiples (xp : 1 < X) (fp : 1 ≤ F) (hf : 0 < f) (hp : 0 ≤ H) {R : ℝ} (rp : 0 ≤ R)
    {T : ℕ → ℝ} (b : ∀ i ∈ range (maxSource X F / f),
      let q := f * (i+1)
      T i ≤ ((q:ℝ)/q.totient)^3 * ((f:ℝ)/q)^3 * (1024^4*heightCost*H) * R) :
    (∑ i ∈ range (maxSource X F / f), T i) ≤ arcLoss X H * R := by
  have l := log_pos xp
  have p : 0 < heightCost := zero_lt_one.trans_le heightCost_one
  have a := arc_cubic_sum hf (maxSource X F/f)
  unfold arcLoss
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity)) rp)
  rw [mul_sum,sum_mul,sum_mul]
  refine sum_le_sum fun i hi => (b i hi).trans ?_
  have q : f*(i+1) ≤ maxSource X F := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hf).mp (mem_range.mp hi)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (arc_denominator xp fp (by positivity) q) (by positivity))
    (by positivity)) rp

end
end GoldbachReview
