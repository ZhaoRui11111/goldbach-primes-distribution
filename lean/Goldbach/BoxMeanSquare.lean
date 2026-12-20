import WindowBounds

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
open scoped ArithmeticFunction.zeta

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}


variable {F B A : ℝ}

def sourceCoeff (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X : ℝ) (z : SourcePoint) :=
  boxCoeff (q:=z.1.1) s k f c X (Additive.ofMul z.1.2,z.2)

lemma sourceCoeff_norm (x : 0 < X) (z : SourcePoint) (s : Finset ℕ)
    (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :
    ‖sourceCoeff s k f c X z‖ = ‖sourceEval s k f c z‖/X := by
  rw [sourceCoeff,coeff_norm x,sourceEval,norm_prod]

def boxLoss (X B : ℝ) :=
  sieveConst*(8388608+2*log X^B)*8388608*meanLoss X

theorem box_mean_square (hs : s.card ≤ 10) (act : Active s k X η)
    (a : LogBudget X A) (ax : A ≤ X) (x : 8388608 ≤ X)
    (lg : 1 ≤ log X) (fp : 1 ≤ F) (bp : 0 ≤ B)
    (kind : ∀ i ∈ s, InputKind (muCut X) (f i)) (c : Cutoff) :
    (∑ z ∈ fullWindow X F B, ‖sourceCoeff s k f c X z‖^2) ≤ boxLoss X B := by
  have xp : 0 < X := by linarith
  obtain ⟨j,h⟩ := source_height a.scale lg fp bp
  have t := conductor_window_bound hs k f c (maxSource X F) j
  have m := active_common_mass hs act a ax x kind c
  have sp := sieveConst_pos
  have up := active_last hs act xp
  simp only [sourceCoeff_norm xp,div_pow,← sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  refine t.trans ?_
  have mp : 0 ≤ lineMass (commonCoeffs s k f c) (lastIndex s k) := by
    unfold lineMass; positivity
  have l : 0 < log X := by linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add up h) sp.le) m mp
    (by positivity)).trans_eq ?_
  unfold boxLoss
  ring

/-- Both bounds of (9), uniform over all effective boxes, F >= 1, and
    cutoff functions. The loss depends on B but not on the arc cutoff. -/
theorem boxBounds9 (bp : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∀ {F : ℝ}, 1 ≤ F →
      ((fullWindow X F B).card:ℝ) ≤ X*(6*log X^B) ∧
      ∀ (η : ℝ) {r : ℕ}, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X η, ∀ c : Cutoff,
        (∑ z ∈ fullWindow X F B, ‖sourceCoeff (slots r) (extendIndex u)
          (ingredients (muCut X) r) c X z‖^2) ≤ boxLoss X B := by
  filter_upwards [eventuallyAllowance (δ:=1/2) (by norm_num) le_rfl,
    eventually_ge_atTop 8388608,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X a x lg
  intro F fp
  refine ⟨window_count a.scale lg fp bp,?_⟩
  intro η r hr u hu c
  exact box_mean_square (slots_small hr) (mem_filter.mp hu).2 a.logsOnly
    (by linarith [a.budget,a.big]) x lg fp bp (fun _ _ => ingredients_kind _ _ _) c

theorem small_coeff_mass (xp : 1 < X) (lg : 1 ≤ log X) (fp : 1 ≤ F) (bp : 0 ≤ B)
    (b : SourcePoint → ℂ) :
    (∑ z ∈ fullWindow X F B with ‖b z‖ < 1/X^2, ‖b z‖^2) ≤ (6*log X^B)/X^3 := by
  have cp := window_count xp lg fp bp
  have p : 0 < X := by linarith
  calc
    _ ≤ ∑ _z ∈ fullWindow X F B, (1/X^2)^2 := by
      refine le_trans (sum_le_sum
        (g:=fun _ => (1/X^2)^2) (fun z hz => pow_le_pow_left₀ (norm_nonneg _) (mem_filter.mp hz).2.le 2))
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right cp (sq_nonneg _)).trans_eq (by field_simp)

end
end GoldbachReview
