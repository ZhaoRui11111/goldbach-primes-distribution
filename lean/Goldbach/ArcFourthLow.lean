import ArcFourthProfile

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


lemma heightWeight_add (a b : ℤ) : heightWeight (a+b) ≤ heightWeight a * heightWeight b := by
  simp only [heightWeight,Int.cast_add,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [abs_add_le (a:ℝ) b, mul_nonneg (abs_nonneg (a:ℝ)) (abs_nonneg (b:ℝ))]

lemma heightWeight_sub (a b : ℤ) : heightWeight (a-b) ≤ heightWeight a * heightWeight b := by
  rw [sub_eq_add_neg]
  exact (heightWeight_add _ _).trans_eq (by simp [heightWeight])

lemma arc_low_pair {t : ℝ} (cap : ∀ j : ℤ, ‖K j t‖ ≤ D/heightWeight j)
    (x : ArcPairIndex f) :
    ‖arcKPair K x t‖ ≤ D^2 / heightWeight (arcPair x).2 := by
  refine (arc_mul_bound (cap x.1.2) (cap x.2.2)).trans ?_
  rw [div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by unfold heightWeight; positivity)
    (heightWeight_add _ _)

lemma arc_low_cross {t : ℝ} (cap : ∀ j : ℤ, ‖K j t‖ ≤ D/heightWeight j)
    (x y : ArcPairIndex f) :
    ‖arcCross K x y t‖ ≤ D^4 / heightWeight (arcDelta x y) := by
  rw [arcCross,norm_mul,Complex.norm_conj]
  have ty := arc_low_pair cap y
  refine (mul_le_mul (arc_low_pair cap x) ty (norm_nonneg _)
    (by unfold heightWeight; positivity)).trans ?_
  rw [div_mul_div_comm,←sq,show D^4 = (D^2)^2 by ring]
  exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg D) 2) (by unfold heightWeight; positivity)
    (heightWeight_sub _ _)

theorem arc_low (W : Finset (Sample f)) (p : ∀ j, ContinuousOn (K j) (Set.Icc (-2) 2))
    (cap : ∀ j : ℤ, ∀ t ∈ Set.Icc (-2:ℝ) 2, ‖K j t‖ ≤ D/heightWeight j) :
    ArcKernel W K (volume.restrict (Set.Icc (-2:ℝ) 2)) (4*D^4) := by
  refine ⟨by positivity,?_,?_⟩
  · intro x _ y _
    have t : ContinuousOn (arcCross K x y) (Set.Icc (-2) 2) :=
      ((p _).mul (p _)).mul ((p _).mul (p _)).star
    exact t.integrableOn_Icc
  · intro x _ y _
    refine (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
      (fun t ht => arc_low_cross (fun j => cap j t ht) x y)).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by norm_num : (-2:ℝ) ≤ 2)]
    ring

theorem BoxSelection.arc_small {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
    {cut : Cutoff} {hc : ContDiff ℝ ∞ cut.g} {X B δ θ ν σ A C : ℝ}
    (b : BoxSelection s k a hc X 1 B δ θ ν σ A C)
    (xp : 1 < X) (p : ∀ j, ContinuousOn (K j) (Set.Icc (-2) 2))
    (cap : ∀ j : ℤ, ∀ t ∈ Set.Icc (-2:ℝ) 2, ‖K j t‖ ≤ D/heightWeight j) :
    arcRestTotal s k a hc X 1 B σ K (volume.restrict (Set.Icc (-2:ℝ) 2)) ≤
      arcLoss X (4*D^4) * (Real.log X ^ C * X^(-(ν+θ)/2)) := by
  apply b.arc_rest xp le_rfl (by positivity)
  intro f inst _ u _
  rw [div_one]
  exact arc_low _ p cap

end
end GoldbachReview
