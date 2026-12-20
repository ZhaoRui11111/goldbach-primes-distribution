import MainArcMerge

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}


def MainArcMinorRowGoal (θ A b P : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, let T := log X^P; ∀ t : ℝ, |t| ≤ T/(2*X) →
    rowEstimate (mainArcMinorErrors T t) X θ b (C*X/log X^(A+2))

/-- The major arcs and all overlap issues are discharged. The remaining input here is
    the minor-arc bound for actual Fourier coefficients, before any Bessel estimate. -/
theorem mainArcFull_of_minor (tp : 0 ≤ θ) (th : θ < 1/2) (bp : 0 ≤ b) (ap : 0 ≤ A)
    (power : (mainArcExponent b:ℝ) + (A+2) ≤ P/2) (hm : MainArcMinorRowGoal θ A b P) :
    FullRowGoal θ A b P := by
  obtain ⟨C,hC,m⟩ := hm
  have d := mainArcRowConstant_pos b
  refine ⟨√(2 * mainArcRowConstant b ^ 2 + 2*C^2),by positivity,?_⟩
  have pp : 0 ≤ P := by linarith [Nat.cast_nonneg (α:=ℝ) (mainArcExponent b)]
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    mainArcRows tp th bp ap power,m,mainArcSpacing_eventually th P] with X x1 lg u v s
  intro t ht
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have r := mainArcRows_merge xp (Real.one_le_rpow lg pp) s (u t ht) (v t ht)
  convert r using 1
  rw [← Real.sqrt_sq (by positivity : 0 ≤
    √(2 * mainArcRowConstant b ^ 2 + 2*C^2)*X/log X^(A+2))]
  congr 1
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

def mainArcMinorCoeff (X T t : ℝ) (q j N : ℕ) :=
  ∫ x in Set.Ioc (0:ℝ) 1 ∩ minorSet X T q,
    primeWave X x * primeWave X (x+j/(q:ℝ)+t) * e (-(N:ℝ)*x)

theorem mainArcMinor_fourier (hq : 0 < q) (hX : 0 < X) (T t : ℝ) (a N : ℕ) :
    mainArcMinor X T t q a N =
      (X:ℂ)^2 / q * ∑ j ∈ range q, e (-(a:ℝ)*j/q) * mainArcMinorCoeff X T t q j N := by
  have h (j : ℕ) : IntegrableOn (fun x : ℝ => e (-(a:ℝ)*j/q) *
      (primeWave X x * primeWave X (x+j/(q:ℝ)+t) * e (-(N:ℝ)*x)))
      (Set.Ioc 0 1 ∩ minorSet X T q) := by
    have h' : Continuous (fun x : ℝ => e (-(a:ℝ)*j/q) *
        (primeWave X x * primeWave X (x+j/(q:ℝ)+t) * e (-(N:ℝ)*x))) := by
      simp_rw [primeWave_eq]
      unfold e
      fun_prop
    exact h'.integrableOn_Icc.mono_set (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self)
  unfold mainArcMinor
  simp_rw [mainArcDensity_normalized hq hX]
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => h j)]
  simp only [mainArcMinorCoeff,integral_const_mul]

end GoldbachReview
end
