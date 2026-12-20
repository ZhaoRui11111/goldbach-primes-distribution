import MajorNonunit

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


open LixiangAnalyticNumberTheory.AnalyticTools.Summation

def majorSeq (q a n : ℕ) : ℂ := if n ≡ a [MOD q] then (Λ n:ℂ) else 0

lemma major_prefix_cast (q a : ℕ) (y : ℝ) :
    (∑ n ∈ Icc 1 ⌊y⌋₊, majorSeq q a n) = (psiAP y q a:ℂ) := by
  rw [psiAP,Complex.ofReal_sum,sum_filter]
  rfl

def majorWave (β y : ℝ) := e (β*y)

lemma major_wave_cont (β : ℝ) : Continuous (majorWave β) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_e_mul β t).continuousAt

lemma major_wave_deriv (β y : ℝ) :
    deriv (majorWave β) y = 2*π*β*Complex.I*majorWave β y :=
  (hasDerivAt_e_mul β y).deriv

lemma major_wave_deriv_cont (β : ℝ) : Continuous (deriv (majorWave β)) := by
  rw [funext (major_wave_deriv β)]
  exact continuous_const.mul (major_wave_cont β)

lemma major_wave_deriv_norm (β y : ℝ) : ‖deriv (majorWave β) y‖ = 2*π*|β| := by
  simp [major_wave_deriv,majorWave,abs_of_pos pi_pos]

lemma major_abel (xp : 0 ≤ x) (β : ℝ) (q a : ℕ) :
    majorColumn x β q a = (psiAP x q a:ℂ)*majorWave β x -
      ∫ t in (0:ℝ)..x, (psiAP t q a:ℂ)*deriv (majorWave β) t := by
  have m := abel_summation_Ioc_one (majorSeq q a) le_rfl xp
    (f:=majorWave β) (fun t _ => (hasDerivAt_e_mul β t).differentiableAt)
    (major_wave_deriv_cont β).continuousOn
  rw [Nat.floor_zero,← Icc_add_one_left_eq_Ioc,zero_add,Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1),
    sum_empty,zero_mul,sub_zero] at m
  simp only [major_prefix_cast] at m
  refine Eq.trans ?_ m
  simp only [majorColumn,sum_filter,majorSeq,ite_mul,zero_mul,majorWave]

lemma major_prefix_int (xp : 0 ≤ x) (β : ℝ) (q a : ℕ) :
    IntervalIntegrable (fun t => (psiAP t q a:ℂ)*deriv (majorWave β) t) volume 0 x := by
  have h := integrableOn_mul_sum_Icc (majorSeq q a) (m:=1) (le_refl (0:ℝ))
    (b:=x) (major_wave_deriv_cont β).continuousOn.integrableOn_Icc
  simp only [major_prefix_cast,mul_comm (deriv (majorWave β) _)] at h
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le xp).mpr h

lemma major_continuous_abel (x β : ℝ) (D : ℂ) :
    D * (∫ t in (0:ℝ)..x, majorWave β t) = D*x*majorWave β x -
      ∫ t in (0:ℝ)..x, D*t*deriv (majorWave β) t := by
  have m := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=x)
    (u:=fun t => D*(t:ℂ)) (u':=fun _ => D) (v:=majorWave β) (v':=deriv (majorWave β))
    (fun t _ => by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul D)
    (fun t _ => (hasDerivAt_e_mul β t).differentiableAt.hasDerivAt)
    (continuous_const.intervalIntegrable _ _) ((major_wave_deriv_cont β).intervalIntegrable _ _)
  rw [Complex.ofReal_zero,mul_zero,zero_mul,sub_zero,intervalIntegral.integral_const_mul] at m
  linear_combination m

end GoldbachReview
end
