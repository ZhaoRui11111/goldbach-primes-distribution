import MajorIntegral

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.PrimeDistribution

variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}


lemma major_column_continuous (X : ℝ) (q a : ℕ) :
    Continuous (fun β => majorColumn X β q a) := by
  unfold majorColumn e
  fun_prop

lemma major_model_continuous (X : ℝ) (q a : ℕ) :
    Continuous (fun β => majorModel X β q a) := by
  have t : Continuous (fun p : ℝ × ℝ => e (p.1*p.2)) := by unfold e; fun_prop
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun β t : ℝ => e (β*t)) t 0 X)

theorem major_pair_continuous (X t : ℝ) (q s a N : ℕ) :
    Continuous (fun β => majorPairAt X t β q s a N) := by
  by_cases h : 0 < q*s
  · simp only [majorPairAt,dite_eq_left h,majorPair]
    refine continuous_finsetSum _ fun r _ => ?_
    exact (((major_column_continuous _ _ _).comp (continuous_id'.add continuous_const)).mul
      (major_column_continuous _ _ _)).sub
      (((major_model_continuous _ _ _).comp (continuous_id'.add continuous_const)).mul
      (major_model_continuous _ _ _))
  · simp only [majorPairAt,dite_eq_right h]
    exact continuous_const

theorem major_pair_interval (X T t : ℝ) (q s a N : ℕ) :
    IntervalIntegrable (fun β => majorPairAt X t β q s a N * e (-(N:ℝ)*β))
      volume (-(T/X)) (T/X) :=
  ((major_pair_continuous X t q s a N).mul (major_wave_cont (-(N:ℝ)))).intervalIntegrable _ _

end GoldbachReview
end
