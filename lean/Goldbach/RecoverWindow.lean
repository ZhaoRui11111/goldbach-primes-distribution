import RecoverMix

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

/-- The interval coefficients may depend on the interval. All three majorants
    used in the row estimates are independent of that choice. -/
def WindowApprox (X : ℝ) (R N : ℕ) (I : Set ℝ) :=
  ∃ c : ℤ → ℂ, (∀ j ∈ FejerFreq R, ‖c j‖ ≤ recoverWeight j) ∧
    (∀ q a : ℕ, 0 < q → ∑ n ∈ Icc 1 N with n ≡ a [MOD q],
      ‖FejerPoly X R c n - I.indicator (fun _ => (1:ℂ)) (n:ℝ)‖ ≤
        100*(X / q / √(R:ℝ) + 1)) ∧
    ‖(∫ y in (0:ℝ)..N, FejerPoly X R c y) - (volume.real I : ℂ)‖ ≤ 100*X/√(R:ℝ)

lemma recover_main_error (hp : 0 < N) (hq : 0 < q) (ev : Even N)
    {f : ℝ → ℂ} {E : ℝ} (hi : ‖(∫ y in (0:ℝ)..N, f y) - (volume.real I : ℂ)‖ ≤ E) :
    ‖weightedMain N q f - (predicted N q I:ℂ)‖ ≤ mainArcScale N q * E := by
  rw [predicted,Complex.ofReal_mul,weightedMain,← mul_sub,norm_mul]
  exact mul_le_mul (recover_density hp hq ev) hi (norm_nonneg _) (mainArcScale_nonneg _ _)

lemma recover_triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem recover_one (x1 : 1 < X) (lg : 1 ≤ log (2*X))
    (hn : N ∈ rows X) (hq : 0 < q) (rp : 1 ≤ R)
    (sp : recoverLoss X * √X ≤ 1/(q:ℝ) * (X/log X^D))
    (sm : recoverLoss X * log X^D ≤ √(R:ℝ))
    (hw : ∀ I : Set ℝ, I.OrdConnected → I ⊆ Set.Ioo 0 (N:ℝ) → WindowApprox X R N I)
    {E : ℤ → ℕ → ℕ → ℝ}
    (he : ∀ j ∈ FejerFreq R, fullErrors (recoverFreq X j) X N q (E j N q)) :
    oneErrors X N q (recoverMix R E N q + recoverCost X D N q) := by
  intro a ha I ord sub
  obtain ⟨c,hc,hs,hi⟩ := hw I ord sub
  have hp : 0 < N := Nat.zero_le _ |>.trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hx := row_upper x1 hn
  have ll : 0 ≤ log (2*X) := by linarith
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
  refine ((recover_triangle _ (sharpColumn N q a I) _).trans (add_le_add
    (recover_prime_power hp hx ll q a I) ((recover_triangle _
      (weightedColumn N q a (FejerPoly X R c)) _).trans
    (add_le_add (recover_approx hx ll (hs q a hq)) ((recover_triangle _
      (weightedMain N q (FejerPoly X R c)) _).trans
    (add_le_add (recover_poly_error hc he ha)
      (recover_main_error hp hq (mem_filter.mp hn).2 hi))))))).trans ?_
  unfold recoverMix
  linarith only [recover_cost x1 lg hp hq rp sp sm]

end
end GoldbachReview
