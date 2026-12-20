import RecoverWindow

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open MeasureTheory

open Filter


open scoped ArithmeticFunction.vonMangoldt
variable {X A b θ P B D : ℝ} {N q a R n : ℕ} {I : Set ℝ}

def recoverConstant (C b : ℝ) := √(2*C^2+2*mainArcRowConstant b^2)

theorem recover_merge (x1 : 1 < X) (lg : 1 ≤ log X) (th : θ < 1/2)
    (hd : (mainArcExponent b:ℝ)+A ≤ D) (C : ℝ)
    {F : ℕ → ℕ → ℝ} (hF : ∀ n ∈ rows X, ∀ q ∈ moduli X θ, 0 ≤ F n q)
    (s : ∑ n ∈ rows X, rowError X θ b F n ^ 2 ≤ X * (C*X/log X^A)^2) :
    (∑ n ∈ rows X, rowError X θ b (fun n q => F n q + recoverCost X D n q) n ^ 2) ≤
      X * (recoverConstant C b * X/log X^A)^2 := by
  have xp : 0 < X := by linarith
  have lp := log_pos x1
  have p (n : ℕ) (hn : n ∈ rows X) : 0 ≤ rowError X θ b F n :=
    sum_nonneg fun q hq => mul_nonneg (by positivity) (hF n hn q hq)
  have d (n : ℕ) : 0 ≤ rowError X θ b (recoverCost X D) n :=
    sum_nonneg fun q _ => mul_nonneg (by positivity) (recover_cost_pos xp lp D n q)
  have m (n : ℕ) (hn : n ∈ rows X) :
      rowError X θ b (fun n q => F n q + recoverCost X D n q) n ^ 2 ≤
        2 * rowError X θ b F n ^ 2 + 2 * mainArcRowWeight b n ^ 2 * (X/log X^A)^2 := by
    have eq : rowError X θ b (fun n q => F n q + recoverCost X D n q) n =
        rowError X θ b F n + rowError X θ b (recoverCost X D) n := by
      simp only [rowError,mul_add,sum_add_distrib]
    rw [eq]
    refine (pow_le_pow_left₀ (add_nonneg (p n hn) (d n)) (add_le_add le_rfl
      (recover_row_cost x1 lg th D hd n)) 2).trans ?_
    linarith only [sq_nonneg (rowError X θ b F n - mainArcRowWeight b n * (X/log X^A))]
  refine (sum_le_sum m).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mainArcRowWeight_moment xp b)
      (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))).trans_eq ?_
  rw [recoverConstant,div_pow,mul_pow,div_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

def WindowRecovery : Prop :=
  ∀ {X : ℝ} {R N : ℕ} {I : Set ℝ}, 0 < X → 1 ≤ R → (N:ℝ) ≤ 2*X →
    I.OrdConnected → I ⊆ Set.Ioo 0 (N:ℝ) → WindowApprox X R N I

theorem recover_rows (win : WindowRecovery) (x1 : 1 < X) (lg : 1 ≤ log X)
    (th : θ < 1/2) (hd : (mainArcExponent b:ℝ)+A ≤ D) (rp : 1 ≤ R)
    (sp : ∀ q ∈ moduli X θ, recoverLoss X * √X ≤ 1/(q:ℝ) * (X/log X^D))
    (sm : recoverLoss X * log X^D ≤ √(R:ℝ))
    (w : ∑ j ∈ FejerFreq R, recoverWeight j ≤ log X^2)
    (C : ℝ)
    (h : ∀ j ∈ FejerFreq R, rowEstimate (fullErrors (recoverFreq X j)) X θ b
      (C*X/log X^(A+2))) :
    rowEstimate oneErrors X θ b (recoverConstant C b * X/log X^A) := by
  have xp : 0 < X := by linarith
  have lp := log_pos x1
  have l : 1 ≤ log (2*X) := lg.trans (log_le_log xp (by linarith))
  obtain ⟨E,he,me⟩ := recover_mix_rows xp lp C w h
  have nn (n : ℕ) (hn : n ∈ rows X) (q : ℕ) (hq : q ∈ moduli X θ) :
      0 ≤ recoverMix R E n q :=
    sum_nonneg fun j hj => mul_nonneg (recover_weight_pos j) (he j hj n hn q hq).1
  refine ⟨fun n q => recoverMix R E n q + recoverCost X D n q,?_,
    recover_merge x1 lg th hd C nn me⟩
  intro n hn q hq
  refine ⟨add_nonneg (nn n hn q hq) (recover_cost_pos xp lp D n q),?_⟩
  exact recover_one x1 l hn (mem_Icc.mp hq).1 rp (sp q hq) sm
    (fun _ ord sub => win xp rp (row_upper x1 hn) ord sub)
    (fun j hj => (he j hj n hn q hq).2)

end
end GoldbachReview
