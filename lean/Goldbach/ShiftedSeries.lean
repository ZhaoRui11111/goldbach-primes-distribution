import IntegerSampling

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

variable {q J N Q : ℕ}


def logTwist (x t : ℝ) := Complex.exp (((x*t:ℝ):ℂ)*Complex.I)
def shifted (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (Y t : ℝ) :=
  ∑ n ∈ Icc 1 N, a n * χ n * logTwist (Y-log n) t
def slopeCoeffs (a : ℕ → ℂ) (Y : ℝ) (n : ℕ) :=
  a n * (((Y-log n:ℝ):ℂ)*Complex.I)

def arithSample (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (j : ℤ) :=
  ∑ n ∈ Icc 1 N, a n * χ n * e (log n/32*j)

lemma logTwist_add (x y t : ℝ) :
    logTwist (x+y) t = logTwist x t * logTwist y t := by
  simp only [logTwist,add_mul,Complex.ofReal_add,Complex.exp_add]

lemma logTwist_norm (x t : ℝ) : ‖logTwist x t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma logTwist_cpow {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    logTwist (-log n) t = (n:ℂ)^(-(Complex.I*(t:ℂ))) := by
  rw [logTwist,Complex.cpow_def_of_ne_zero (by exact_mod_cast (by omega : n ≠ 0))]
  have e : Complex.log (n:ℂ) = ↑(log (n:ℝ)) := by
    rw [Complex.ofReal_log (by positivity),Complex.ofReal_natCast]
  rw [e]
  push_cast
  congr 1
  ring

lemma logTwist_sample (n : ℕ) (j : ℤ) :
    logTwist (-log n) (clockPoint j) = e (log n/32*j) := by
  unfold clockPoint logTwist e
  push_cast
  congr 1
  ring

lemma shifted_shift (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (Y t : ℝ) :
    ‖shifted a N χ Y t‖ = ‖shifted a N χ 0 t‖ := by
  have e : shifted a N χ Y t = logTwist Y t * shifted a N χ 0 t := by
    rw [shifted,shifted,mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [zero_sub,sub_eq_add_neg,logTwist_add]
    ring
  rw [e,norm_mul,logTwist_norm,one_mul]

lemma shifted_sample (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (Y : ℝ) (j : ℤ) :
    ‖shifted a N χ Y (clockPoint j)‖ = ‖arithSample a N χ j‖ := by
  rw [shifted_shift]
  simp only [shifted,arithSample,zero_sub,logTwist_sample]

lemma shifted_cont (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (Y : ℝ) :
    Continuous (shifted a N χ Y) := by
  unfold shifted logTwist
  fun_prop

lemma shifted_deriv (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (Y t : ℝ) :
    HasDerivAt (shifted a N χ Y) (shifted (slopeCoeffs a Y) N χ Y t) t := by
  apply HasDerivAt.fun_sum (u:=Icc 1 N)
    (A:=fun n x => a n*χ n*logTwist (Y-log n) x)
    (A':=fun n => slopeCoeffs a Y n * χ n * logTwist (Y-log n) t)
  intro n _
  have l : HasDerivAt (fun x => (Y-log n)*x) (Y-log n) t := by
    simpa using (hasDerivAt_id' t).const_mul (Y-log n)
  have ht := ((l.ofReal_comp.mul_const Complex.I).cexp).const_mul (a n*χ n)
  convert ht using 1
  · rfl
  unfold slopeCoeffs logTwist
  ring

def meanTime (a : ℕ → ℂ) (N J : ℕ) (χ : DirichletCharacter ℂ q) :=
  ∫ t in (-(J:ℝ))..J, ‖shifted a N χ 0 t‖^2

theorem sample_to_mean (a : ℕ → ℂ) (N : ℕ) (hj : 1 ≤ J)
    (χ : DirichletCharacter ℂ q) (Y : ℝ) :
    (∑ j ∈ Icc (-(J:ℤ)) J, ‖arithSample a N χ j‖^2) ≤
      8*(meanTime a N J χ + meanTime (slopeCoeffs a Y) N J χ) := by
  have t := integer_sampling (shifted_deriv a N χ Y) (shifted_cont _ _ _ _) hj
  simp only [shifted_sample,sampleEnergy] at t
  have u : Continuous (fun t => ‖shifted a N χ Y t‖^2) := (shifted_cont _ _ _ _).norm.pow 2
  have v : Continuous (fun t => ‖shifted (slopeCoeffs a Y) N χ Y t‖^2) :=
    (shifted_cont _ _ _ _).norm.pow 2
  rw [intervalIntegral.integral_add (u.intervalIntegrable _ _) (v.intervalIntegrable _ _)] at t
  simp only [shifted_shift a N χ Y,shifted_shift (slopeCoeffs a Y) N χ Y] at t
  exact t

end
end GoldbachReview
