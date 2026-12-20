import MainArcFibre

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}


lemma mainArcDensity_continuous (X t : ℝ) (q a N : ℕ) :
    Continuous (mainArcDensity X t q a N) := by
  unfold mainArcDensity majorColumn mainArcSeq e
  fun_prop

lemma mainArcProduct_continuous (X t : ℝ) (q s a N : ℕ) :
    Continuous (fun β => mainArcProduct majorColumn X t β q s a N) := by
  by_cases h : 0 < q*s
  · simp only [mainArcProduct,dite_eq_left h]
    refine continuous_finsetSum _ fun r _ => ?_
    exact ((major_column_continuous _ _ _).comp (continuous_id'.add continuous_const)).mul
      (major_column_continuous _ _ _)
  · simp only [mainArcProduct,dite_eq_right h]
    exact continuous_const

def mainArcCenters (X T t : ℝ) (q a N : ℕ) :=
  ∑ l ∈ Icc 1 ⌊T⌋₊, ∑ b ∈ range (q*l) with b.Coprime l,
    ∫ β in -(T/X)..T/X, mainArcDensity X t q a N (β + b/(q*l:ℕ))


theorem mainArcCenters_eq (hq : 0 < q) (X T t : ℝ) (a N : ℕ) :
    mainArcCenters X T t q a N = mainArcDiscrete X T t q a N := by
  have hc (l b : ℕ) : Continuous (fun β => mainArcDensity X t q a N (β + b/(q*l:ℕ))) :=
    (mainArcDensity_continuous X t q a N).comp (continuous_id'.add continuous_const)
  have hd (s : ℕ) : Continuous (fun β => (q:ℂ)*s*majorMobius T s *
      (mainArcProduct majorColumn X t β q s a N * e (-(N:ℝ)*β))) :=
    continuous_const.mul ((mainArcProduct_continuous X t q s a N).mul (major_wave_cont (-(N:ℝ))))
  calc
    _ = ∫ β in -(T/X)..T/X, ∑ l ∈ Icc 1 ⌊T⌋₊, ∑ b ∈ range (q*l) with b.Coprime l,
        mainArcDensity X t q a N (β + b/(q*l:ℕ)) := by
      rw [intervalIntegral.integral_finsetSum (fun l _ =>
        (continuous_finsetSum _ fun b _ => hc l b).intervalIntegrable _ _)]
      exact sum_congr rfl fun l _ => (intervalIntegral.integral_finsetSum
        (fun b _ => (hc l b).intervalIntegrable _ _)).symm
    _ = _ := by
      simp_rw [mainArcCenters_point hq]
      rw [intervalIntegral.integral_finsetSum (fun s _ => (hd s).intervalIntegrable _ _)]
      exact sum_congr rfl fun s _ => intervalIntegral.integral_const_mul _ _

theorem mainArcCenters_formula (hq : 0 < q) (ha : admissible N q a) (ev : Even N)
    (X T t : ℝ) :
    mainArcCenters X T t q a N =
      majorReplacement X T t q a N + mainArcFinite N q T * mainArcIntegral X T t N := by
  rw [mainArcCenters_eq hq, mainArcDiscrete_eq hq ha ev]

theorem mainArcCenters_bound (hq : 0 < q) (ha : admissible N q a) (ev : Even N)
    (hN : 0 < N) (hX : 1 ≤ X) (ht : 0 < T) (hu : |t| ≤ T/(2*X)) (hx : (q:ℝ) ≤ 2*X) :
    ‖mainArcCenters X T t q a N -
      ((singular N / admissibleCount N q:ℝ):ℂ) * mainArcIntegral X T t N‖ ≤
    majorReplacementBound X T q +
      ((q:ℝ)/(q.totient:ℝ)^2 * (mainArcH N / √T)) * ‖mainArcIntegral X T t N‖ := by
  rw [mainArcCenters_formula hq ha ev,add_sub_assoc,← sub_mul]
  refine (norm_add_le _ _).trans (add_le_add
    (major_replacement_point hX ht.le hu hq hx ha.2.1 N) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (mainArcFinite_tail hN hq ev ht) (norm_nonneg _)

end GoldbachReview
end
