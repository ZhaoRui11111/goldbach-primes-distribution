import MainArcTails

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}


def mainArcSegment (N : ℕ) (t : ℝ) : ℂ :=
  ∫ y in (0:ℝ)..N, e (t*y)

lemma mainArcSegment_bound (N : ℕ) (t : ℝ) :
    ‖mainArcSegment N t‖ ≤ N := by
  have h (y : ℝ) (_ : y ∈ Set.uIoc (0:ℝ) N) : ‖e (t*y)‖ ≤ 1 := (norm_e _).le
  simpa [mainArcSegment] using intervalIntegral.norm_integral_le_of_norm_le_const h

def mainArcScale (N q : ℕ) : ℝ := (q:ℝ)/(q.totient:ℝ)^2 * mainArcH N

lemma mainArcScale_nonneg (N q : ℕ) : 0 ≤ mainArcScale N q :=
  mul_nonneg (by positivity) (mainArcH_nonneg _)

theorem mainArcCenter_recovery (hq : 0 < q) (ha : admissible N q a) (ev : Even N)
    (hN : 0 < N) (hX : 1 ≤ X) (ht : 1 ≤ T) (hu : |t| ≤ T/(2*X))
    (hx : (q:ℝ) ≤ 2*X) (hn : (N:ℝ) ≤ 2*X) :
    ‖mainArcCenters X T t q a N - fullPrediction N q t‖ ≤
      majorReplacementBound X T q + mainArcScale N q *
        (6 * X / √T + ‖mainArcLine X t N - mainArcSegment N t‖) := by
  have hp : 0 < T := by linarith
  have xp : 0 < X := by linarith
  have ht' : √T ≤ T := (Real.sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩)
  have h₁ : ‖mainArcIntegral X T t N - mainArcSegment N t‖ ≤
      4 * X / √T + ‖mainArcLine X t N - mainArcSegment N t‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mainArcLine X t N) _).trans
      (add_le_add ?_ le_rfl)
    exact (mainArcIntegral_tail xp hp hu N).2.trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) ht')
  let D := ((singular N / admissibleCount N q:ℝ):ℂ)
  have h₂ : ‖mainArcFinite N q T - D‖ ≤ mainArcScale N q / √T :=
    (mainArcFinite_tail hN hq ev hp).trans_eq (by unfold mainArcScale; ring)
  have e : mainArcCenters X T t q a N - fullPrediction N q t =
      majorReplacement X T t q a N +
      (mainArcFinite N q T * (mainArcIntegral X T t N - mainArcSegment N t) +
        (mainArcFinite N q T - D) * mainArcSegment N t) := by
    rw [mainArcCenters_formula hq ha ev,fullPrediction]
    unfold D mainArcSegment
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add
    (major_replacement_point hX hp.le hu hq hx ha.2.1 N) ?_)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add
    (mul_le_mul (mainArcFinite_bound hN q T) h₁ (norm_nonneg _) (mainArcScale_nonneg N q))
    (mul_le_mul h₂ ((mainArcSegment_bound N t).trans hn) (norm_nonneg _)
      (div_nonneg (mainArcScale_nonneg N q) (Real.sqrt_nonneg _)))).trans_eq ?_
  unfold mainArcScale
  ring

theorem mainArcFull_reduction (hq : 0 < q) (ha : admissible N q a) (ev : Even N)
    (hN : 0 < N) (hX : 1 ≤ X) (ht : 1 ≤ T) (hu : |t| ≤ T/(2*X))
    (hx : (q:ℝ) ≤ 2*X) (hn : N ≤ ⌊2*X⌋₊) :
    ‖fullLambda N q a t - fullPrediction N q t‖ ≤
      ‖(∫ x in (0:ℝ)..1, mainArcDensity X t q a N x) - mainArcCenters X T t q a N‖ +
      (majorReplacementBound X T q + mainArcScale N q *
        (6 * X / √T + ‖mainArcLine X t N - mainArcSegment N t‖)) := by
  have he := mainArcFull hn q a t 0
  rw [zero_add] at he
  rw [he]
  have hx' : 0 ≤ 2*X := by linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ (mainArcCenters X T t q a N) _).trans
    (add_le_add le_rfl (mainArcCenter_recovery hq ha ev hN hX ht hu hx
      ((Nat.cast_le.mpr hn).trans (Nat.floor_le hx'))))

end GoldbachReview
end
