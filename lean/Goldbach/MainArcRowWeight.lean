import MainArcCost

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


def mainArcRowWeight (b : ℝ) (N : ℕ) := 1 + 6 * mainArcLoss b * mainArcH N

lemma mainArcRowWeight_nonneg (b : ℝ) (N : ℕ) : 0 ≤ mainArcRowWeight b N :=
  add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (mainArcLoss_pos b).le)
    (mainArcH_nonneg N))

def mainArcRowConstant (b : ℝ) :=
  √(4 + 4 * (6*mainArcLoss b)^2 * mainArcConstant 4^2 * mainArcConstant 8)

lemma mainArcRowConstant_pos (b : ℝ) : 0 < mainArcRowConstant b := by
  have := mainArcConstant_pos 8
  unfold mainArcRowConstant
  positivity

theorem mainArcRowWeight_moment (xp : 0 < X) (b : ℝ) :
    (∑ n ∈ rows X, mainArcRowWeight b n ^ 2) ≤ X * mainArcRowConstant b ^ 2 := by
  let k := ⌊2*X⌋₊
  have he : rows X ⊆ Icc 1 k := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨by omega,h2⟩
  have hp (n : ℕ) :
      mainArcRowWeight b n ^ 2 ≤ 2 + 2 * (6 * mainArcLoss b)^2 * mainArcH n ^ 2 := by
    rw [mainArcRowWeight]
    nlinarith [sq_nonneg (1 - 6*mainArcLoss b * mainArcH n)]
  have hu : (k:ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
  have h8 := mainArcConstant_pos 8
  refine (sum_le_sum_of_subset_of_nonneg he (fun n _ _ => sq_nonneg (mainArcRowWeight b n))).trans
    ((sum_le_sum fun n _ => hp n).trans ?_)
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ((mainArcH_second_moment k).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu h8.le) (sq_nonneg _)))
        (by positivity : (0:ℝ) ≤ 2 * (6*mainArcLoss b)^2))).trans_eq ?_
  rw [mainArcRowConstant,Real.sq_sqrt (by positivity)]
  ring

lemma mainArcSaving (xp : 0 < X) (lg : 1 ≤ log X)
    (power : (mainArcExponent b:ℝ) + (A+2) ≤ P/2) (N : ℕ) :
    (mainArcLoss b * log X^(mainArcExponent b)) * (mainArcH N * (6*X/√(log X^P))) ≤
    (6 * mainArcLoss b * mainArcH N) * (X/log X^(A+2)) := by
  have lp : 0 < log X := by linarith
  have l := mainArcLoss_pos b
  have h := mainArcH_nonneg N
  have hu : log X^(mainArcExponent b) * log X^(A+2) ≤ √(log X^P) := by
    rw [← rpow_natCast,← rpow_add lp,Real.sqrt_eq_rpow,← Real.rpow_mul lp.le]
    exact rpow_le_rpow_of_exponent_le lg (power.trans_eq (by ring))
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hu) h)
    (by positivity : 0 ≤ mainArcLoss b * log X^(mainArcExponent b))) ?_
  apply le_of_eq
  field_simp

end GoldbachReview
end
