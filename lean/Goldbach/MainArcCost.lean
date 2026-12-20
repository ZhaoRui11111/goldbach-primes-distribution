import MainArcInversion
import ConductorMultiples

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

open LixiangAnalyticNumberTheory.AdditiveNumberTheory


def mainArcErrors (T t X : ℝ) (N q : ℕ) (d : ℝ) : Prop :=
  ∀ a, admissible N q a → ‖mainArcCenters X T t q a N - fullPrediction N q t‖ ≤ d

def mainArcCost (X T : ℝ) (N q : ℕ) :=
  majorReplacementBound X T q + mainArcScale N q * (6*X/√T)

lemma mainArcCost_bound (hX : 1 < X) (ht : 1 ≤ T) (hu : |t| ≤ T/(2*X))
    (hn : N ∈ rows X) (hq : 0 < q) (hx : (q:ℝ) ≤ 2*X) :
    mainArcErrors T t X N q (mainArcCost X T N q) := by
  have hp : 0 < N := Nat.zero_le _ |>.trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
  have ev : Even N := (mem_filter.mp hn).2
  have hl := mainArcLine_eq (by linarith : 0 < X) (row_upper hX hn) t
  intro a ha
  simpa only [mainArcCost,hl,sub_self,norm_zero,add_zero] using
    mainArcCenter_recovery hq ha ev hp hX.le ht hu hx (row_upper hX hn)

def mainArcExponent (b : ℝ) : ℕ := 2 + 2^⌈b⌉₊

def mainArcLoss (b : ℝ) : ℝ := 36 * 2^(mainArcExponent b)

lemma mainArcLoss_pos (b : ℝ) : 0 < mainArcLoss b := by
  unfold mainArcLoss; positivity

lemma mainArcModulus_limit (x1 : 1 ≤ X) (th : θ < 1/2) (hq : q ∈ moduli X θ) :
    (q:ℝ) ≤ X := by
  have xp : 0 < X := by linarith
  exact (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans ((Nat.floor_le (by positivity)).trans
    (rpow_le_self_of_one_le x1 (by linarith)))

lemma mainArcModulus_point (x1 : 1 ≤ X) (th : θ < 1/2) (hq : q ∈ moduli X θ) (b : ℝ) :
    tau q^b * ((q:ℝ)/(q.totient:ℝ)^2) ≤
      (6*(1+log X))^2 * (tau q^⌈b⌉₊/q) := by
  have qp : 0 < q := (mem_Icc.mp hq).1
  have qp' : 0 < (q:ℝ) := by positivity
  have qt : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr qp
  have h := (div_totient_le_six_mul_log qp).trans
    (show 6*(1+log q) ≤ 6*(1+log X) by linarith [log_le_log qp' (mainArcModulus_limit x1 th hq)])
  have u : tau q^b ≤ tau q^⌈b⌉₊ := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (tau_ge_one_major qp) (Nat.le_ceil b)
  have tp := zero_le_one.trans (tau_ge_one_major qp)
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) h 2)
    (div_le_div_of_nonneg_right u qp'.le) (by positivity) (sq_nonneg _))
  apply le_of_eq
  field_simp

theorem mainArcModulus_sum (x1 : 1 ≤ X) (lg : 1 ≤ log X) (th : θ < 1/2) (b : ℝ) :
    (∑ q ∈ moduli X θ, tau q^b * ((q:ℝ)/(q.totient:ℝ)^2)) ≤
      mainArcLoss b * log X^(mainArcExponent b) := by
  have xp : 0 < X := by linarith
  have le : (⌊X^θ⌋₊:ℝ) ≤ X^θ := Nat.floor_le (by positivity)
  have n := le.trans (rpow_le_self_of_one_le x1 (by linarith))
  refine (sum_le_sum fun q hq => mainArcModulus_point x1 th hq b).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (major_harmonic x1 _ n ⌈b⌉₊) (sq_nonneg _)).trans ?_
  calc
    _ = 36 * (1+log X)^(mainArcExponent b) := by
      rw [mainArcExponent,pow_add]; ring
    _ ≤ 36 * (2*log X)^(mainArcExponent b) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by norm_num)
    _ = _ := by rw [mainArcLoss,mul_pow,mul_assoc]

end GoldbachReview
end
