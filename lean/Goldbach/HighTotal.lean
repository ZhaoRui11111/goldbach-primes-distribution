import HighCut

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

variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}
variable {i : ℕ} {j : ℤ} {η D x : ℝ}
variable {G C : ℝ}

/-- The cost of all denominators, boxes and scales is fixed before we pick B. -/
theorem gauss_high (gp : 0 ≤ G) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
    ∃ H : ℝ → ℝ, IntegrableOn H (Set.Ioc 0 1) ∧
      (∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ (q a i : ℕ) [NeZero q], (q,a) ∈ arcList X →
        x ∈ scaleTile X (q,a) i →
        ‖arcHigh q a (primeCutoff_smooth (primeWidth X G)) X (primeWidth X G)
          (arcOffsetX X (q,a) x) (2^i) B‖^2 ≤ H x) ∧
      X*(∫ x in Set.Ioc (0:ℝ) 1, H x) ≤ log X^(-G-10) := by
  obtain ⟨C,cp,hc⟩ := prime_kernel_high
  obtain ⟨A,ap,hA⟩ := high_price_log gp cp
  let B := A+G+10
  have bp : 0 < B := by unfold B; positivity
  refine ⟨B,bp,?_⟩
  filter_upwards [hc G gp B bp,hA,eventually_ge_atTop 8388608,primeWidth_bounds gp,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventuallyAllowance (δ:=1/2) (by norm_num) le_rfl] with X h m xp w l a
  let D := C*log X^(4*G+80)
  let η := primeWidth X G
  choose H ih th bd using fun i => high_at_scale (primeCutoff_smooth η)
    (primeCutoff_window w.1 w.2.1) xp a l bp i h
  obtain ⟨ihs,hi⟩ := gauss_integral_sum (X:=X) (range (depth X+1)) H
    (4*highPrice X D/log X^B) (fun i _ => ⟨ih i,bd i⟩)
  refine ⟨_,ihs,?_,hi.trans ?_⟩
  · intro x hx q a' i inst ha t
    have r := th i x hx
    simp_rw [fun j => modeFold_eq (primeCutoff_smooth η) a.scale η j ⟨hx.1.le,hx.2⟩ ha t] at r
    exact r.trans (single_le_sum (f:=fun j => H j x)
      (fun j _ => (sq_nonneg _).trans (th j x hx)) (tile_index a.scale.le ha t))
  · rw [card_range,Nat.cast_add,Nat.cast_one,← mul_div_assoc]
    have lp := log_pos a.scale
    have hp := highPrice_pos a.scale D
    calc
      _ ≤ (8*(1+log X))*(4*highPrice X D)/log X^B := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (depth_bound a.scale) (by positivity : 0 ≤ 4*highPrice X D))
          (by positivity : 0 ≤ log X^B)
      _ ≤ log X^A/log X^B := div_le_div_of_nonneg_right m.2 (by positivity)
      _ = _ := by rw [← rpow_sub lp]; congr 1; unfold B; ring


end
end GoldbachReview
