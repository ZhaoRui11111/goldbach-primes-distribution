import ArcFourthNumerators

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open LixiangAnalyticNumberTheory.DirichletLFunctions
variable {f q : ℕ} {W : Finset (Sample f)} {K : ℤ → ℝ → ℂ}
  {c : Sample f → ℂ} {μ : Measure ℝ} {D H : ℝ}


/-- Analytic input: cancellation after integration, even for unequal height sums. -/
structure ArcKernel (W : Finset (Sample f)) (K : ℤ → ℝ → ℂ) (μ : Measure ℝ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  integrable : ∀ x ∈ W ×ˢ W, ∀ y ∈ W ×ˢ W, Integrable (arcCross K x y) μ
  bound : ∀ x ∈ W ×ˢ W, ∀ y ∈ W ×ˢ W,
    ‖∫ t, arcCross K x y t ∂μ‖ ≤ H * (1/heightWeight (arcDelta x y))

variable [NeZero q]

def arcFourth (d : f ∣ q) (W : Finset (Sample f)) (c : Sample f → ℂ) (K : ℤ → ℝ → ℂ)
    (μ : Measure ℝ) : ℝ :=
  ∫ t, ∑ a : ZMod q, ‖arcWave d W c K a t‖^4 ∂μ

lemma arcFourth_nonneg (d : f ∣ q) : 0 ≤ arcFourth d W c K μ :=
  integral_nonneg (fun _ => sum_nonneg (fun _ _ => by positivity))

lemma ArcKernel.expand (k : ArcKernel W K μ H) (d : f ∣ q) (c : Sample f → ℂ) :
    (arcFourth d W c K μ:ℂ) =
      ∑ x ∈ W ×ˢ W, ∑ y ∈ W ×ˢ W, arcGram q c x y * ∫ t, arcCross K x y t ∂μ := by
  have h (x : ArcPairIndex f) (hx : x ∈ W ×ˢ W) (y : ArcPairIndex f) (hy : y ∈ W ×ˢ W) :
      Integrable (fun t => arcGram q c x y * arcCross K x y t) μ :=
    (k.integrable x hx y hy).const_mul _
  rw [arcFourth,← integral_complex_ofReal]
  simp only [arcWave_fourth]
  rw [integral_finsetSum _ (fun x hx => integrable_finsetSum _ (h x hx))]
  refine sum_congr rfl fun x hx => ?_
  rw [integral_finsetSum _ (h x hx)]
  exact sum_congr rfl fun y _ => integral_const_mul _ _

omit [NeZero q] in
lemma arcDuo_bound (cap : ∀ z ∈ W, ‖c z‖ ≤ D) {x : ArcPairIndex f} (hx : x ∈ W ×ˢ W) :
    ‖arcDuo c x‖ ≤ D^2 := by
  obtain ⟨a,b⟩ := mem_product.mp hx
  rw [arcDuo,norm_mul,sq]
  exact mul_le_mul (cap _ a) (cap _ b) (norm_nonneg _) ((norm_nonneg _).trans (cap _ a))

omit [NeZero q] in
lemma ArcKernel.term (k : ArcKernel W K μ H) (q : ℕ) (cap : ∀ z ∈ W, ‖c z‖ ≤ D)
    (x : ArcPairIndex f) (hx : x ∈ W ×ˢ W) (y : ArcPairIndex f) (hy : y ∈ W ×ˢ W) :
    ‖arcGram q c x y * ∫ t, arcCross K x y t ∂μ‖ ≤
    (q.totient:ℝ)*D^4*H *
      (if (arcPair x).1 = (arcPair y).1 then 1/heightWeight (arcDelta x y) else 0) := by
  by_cases e : (arcPair x).1 = (arcPair y).1
  · simp only [arcGram,e,ite_true,norm_mul,Complex.norm_conj,Complex.norm_natCast]
    have p := mul_le_mul (arcDuo_bound cap hx) (arcDuo_bound cap hy)
      (norm_nonneg _) (sq_nonneg _)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _))
      (k.bound x hx y hy) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · simp [arcGram,e]

theorem ArcKernel.fourth (k : ArcKernel W K μ H) (d : f ∣ q) (cap : ∀ z ∈ W, ‖c z‖ ≤ D) :
    arcFourth d W c K μ ≤ (q.totient:ℝ)*D^4*H * ((W.addEnergy W:ℝ)*heightCost) := by
  rw [← Real.norm_of_nonneg (arcFourth_nonneg d),← Complex.norm_real,k.expand]
  have p := k.nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (arcPairs_decay W)
    (by positivity : 0 ≤ (q.totient:ℝ)*D^4*H))
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun x hx => ?_
  rw [mul_sum]
  exact norm_sum_le_of_le _ (k.term q cap x hx)

end
end GoldbachReview
