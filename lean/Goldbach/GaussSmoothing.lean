import GaussSeries
import CircleSampling

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

namespace GoldbachReview

open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open MeasureTheory

variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X η : ℝ}

/-- This inner cutoff changes the sharp sum only on two short intervals.
    It is a difference of translates at the same scale. -/
def primeWindow (η t : ℝ) : ℝ :=
  smoothTransition ((t-η)/η) - smoothTransition ((t-(2-η))/η)

def primeCutoff (η t : ℝ) := (primeWindow η t : ℂ)

theorem primeCutoff_smooth (η : ℝ) : ContDiff ℝ ∞ (primeCutoff η) := by
  have p : ContDiff ℝ ∞ (primeWindow η) := by unfold primeWindow; fun_prop
  exact contDiff_iff_contDiffAt.mpr fun _ => complex_lift p.contDiffAt

lemma primeWindow_unit (hp : 0 < η) (hu : η ≤ 1) (t : ℝ) :
    0 ≤ primeWindow η t ∧ primeWindow η t ≤ 1 := by
  unfold primeWindow
  refine ⟨sub_nonneg.mpr (smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hp.le)),?_⟩
  exact (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)

theorem primeCutoff_bounds (hp : 0 < η) (hu : η ≤ 1) (t : ℝ) :
    ‖primeCutoff η t‖ ≤ 1 ∧ ‖1-primeCutoff η t‖ ≤ 1 := by
  obtain ⟨a,b⟩ := primeWindow_unit hp hu t
  rw [primeCutoff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr b)]
  exact ⟨b,sub_le_self _ a⟩

theorem primeCutoff_support (hp : 0 < η) (hu : η ≤ 1)
    {t : ℝ} (nz : primeCutoff η t ≠ 0) : η < t ∧ t < 2 := by
  unfold primeCutoff primeWindow at nz
  constructor
  · by_contra! b
    have e : (t-η)/η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    have h : (t-(2-η))/η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    simp [smoothTransition.zero_of_nonpos e,smoothTransition.zero_of_nonpos h] at nz
  · by_contra! b
    have e : 1 ≤ (t-η)/η := (le_div_iff₀ hp).mpr (by linarith)
    have h : 1 ≤ (t-(2-η))/η := (le_div_iff₀ hp).mpr (by linarith)
    simp [smoothTransition.one_of_one_le e,smoothTransition.one_of_one_le h] at nz

theorem primeCutoff_window (hp : 0 < η) (hu : η ≤ 1) :
    RealWindow η (primeCutoff η) := by
  intro t nz
  obtain ⟨a,b⟩ := primeCutoff_support hp hu nz
  exact ⟨a.le,by linarith⟩

theorem primeCutoff_one (hp : 0 < η) {t : ℝ} (l : 2*η ≤ t) (u : t ≤ 2-η) :
    primeCutoff η t = 1 := by
  have a : 1 ≤ (t-η)/η := (le_div_iff₀ hp).mpr (by linarith)
  have b : (t-(2-η))/η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  simp [primeCutoff,primeWindow,smoothTransition.one_of_one_le a,smoothTransition.zero_of_nonpos b]

lemma primeCutoff_sum (hp : 0 < η) (hu : η ≤ 1) (xp : 1 ≤ X) (x : ℝ) :
    smoothMangoldt (primeCutoff η) X x =
    (∑ n ∈ Icc 1 ⌊2*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
      (primeCutoff η (n/X) * e ((n:ℝ)*x))) / (X:ℂ) := by
  have p : 0 < X := by linarith
  unfold smoothMangoldt
  congr 1
  symm
  refine sum_subset (Icc_subset_Icc_right (Nat.floor_mono (by linarith : 2*X ≤ 3*X))) ?_
  intro n hn ne
  have h : primeCutoff η (n/X) = 0 := by
    by_contra nz
    have u := (div_lt_iff₀ p).mp (primeCutoff_support hp hu nz).2
    exact ne (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_floor u.le⟩)
  rw [h,zero_mul,mul_zero]

end
end GoldbachReview
