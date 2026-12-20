import ZeroFrequency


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
open scoped ArithmeticFunction.zeta

variable {ι : Type*} {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {s : Finset ι}
  {v : ι → ℝ} {k : ι → ℕ} {f : ι → ArithmeticFunction ℝ} {c : Cutoff}
  {X h A : ℝ}


def WeightBudget (c : Cutoff) (X A : ℝ) : Prop :=
  ∀ k : ℕ, ∀ f : ArithmeticFunction ℝ, (f = (ζ : ArithmeticFunction ℝ) ∨
    f = ArithmeticFunction.log) → (2:ℝ)^k ≤ X^2 →
    ∃ R : ℝ, (10982400*(8*R))^4 ≤ A ∧ Nonempty (Smooth4 (bump c k f) R)

theorem eventuallyWeightBudget (hc : ContDiff ℝ ∞ c.g) {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, WeightBudget c X (X^δ) := by
  obtain ⟨D,p,b⟩ := uniformWeights hc
  have d : 0 < D := by linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (isLittleO_log_rpow_atTop (by linarith : 0 < δ/4)).bound
      (show (0:ℝ) < 1/(263577600*D) by positivity)] with X xp l t
  have x : 0 < X := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos (log_pos xp),abs_of_pos (rpow_pos_of_pos x _)] at t
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)] at t
  intro k f kind size
  obtain ⟨R,up,⟨w⟩⟩ := b k f kind
  refine ⟨R,?_,⟨w⟩⟩
  have h := log_le_log (by positivity) size
  rw [log_pow X,Nat.cast_ofNat] at h
  have r := w.d₀.pos
  calc
    _ ≤ (X^(δ/4))^4 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [mul_le_mul_of_nonneg_left (show 1+log (2^k:ℝ) ≤ 3*log X by linarith) d.le]
    _ = _ := by rw [← rpow_mul_natCast x.le]; norm_num

lemma WeightBudget.regular {hc : ContDiff ℝ ∞ c.g}
    (b : WeightBudget c X A) (a : Allowance X A) (r : PrimeLayer s v k f c W J X A h)
    (prim : ∀ z ∈ W, (ch z).IsPrimitive)
    (keep : q = 1 → ∀ i ∈ s,
      (f i = (ζ : ArithmeticFunction ℝ) ∨ f i = ArithmeticFunction.log) →
      ∀ z ∈ W, 2*‖zeroTerm hc (k i) (f i) z‖ ≤ ‖(packets c f k i).eval z‖) :
    RegularLayer s k f hc W J X A := by
  refine ⟨prim,keep,?_⟩
  intro i hi kind _
  have size := ((r.input a).factors.size a r.prod).2.2 i hi
  obtain ⟨R,loss,⟨w⟩⟩ := b (k i) (f i) kind size
  have rp := w.d₀.pos
  exact ⟨_,by positivity,loss, fun z _ sign hs => oscillation_of_smooth4 hc w z.2 sign hs⟩

end
end GoldbachReview
