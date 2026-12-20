import BoxTransform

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

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

variable {q N : ℕ}


/-- A fixed smooth window in y=log(v)/32, equal to one on
    [2^(-10),2^10] in v and supported strictly inside (2^(-11),2^11). -/
def logWindow (y : ℝ) :=
  Real.smoothTransition (21 - 64*y/log 2) * Real.smoothTransition (21 + 64*y/log 2)

lemma logWindow_smooth : ContDiff ℝ ∞ logWindow := by
  unfold logWindow
  fun_prop

lemma logWindow_one {y : ℝ} (h : |32*y| ≤ 10*log 2) : logWindow y = 1 := by
  have p : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨u,v⟩ := _root_.abs_le.mp h
  have l : 64*y/log 2 ≤ 20 := (div_le_iff₀ p).mpr (by linarith)
  have r : -20 ≤ 64*y/log 2 := (le_div_iff₀ p).mpr (by linarith)
  unfold logWindow
  rw [smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith),mul_one]

lemma logWindow_off {y : ℝ} (h : 21*log 2 ≤ |64*y|) : logWindow y = 0 := by
  have p : 0 < log 2 := log_pos (by norm_num)
  unfold logWindow
  rcases le_total 0 (64*y) with h₁|h₁
  · rw [abs_of_nonneg h₁] at h
    have t := (le_div_iff₀ p).mpr h
    rw [smoothTransition.zero_of_nonpos (by linarith),zero_mul]
  · rw [abs_of_nonpos h₁] at h
    have t : 64*y/log 2 ≤ -21 := (div_le_iff₀ p).mpr (by linarith)
    rw [smoothTransition.zero_of_nonpos (show 21+64*y/log 2 ≤ 0 by linarith),mul_zero]

def logTest (w : ℝ → ℂ) (X W y : ℝ) : ℂ :=
  (logWindow y:ℂ) * w (W*Real.exp (32*y)/X)

lemma logTest_support (w : ℝ → ℂ) (X W : ℝ) {y : ℝ} (h : 1/2 ≤ |y|) :
    logTest w X W y = 0 := by
  rw [logTest,logWindow_off,Complex.ofReal_zero,zero_mul]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]
  linarith [log_two_lt_d9]

lemma logTest_compact (w : ℝ → ℂ) (X W : ℝ) : HasCompactSupport (logTest w X W) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=-(1/2:ℝ)) (b:=1/2))
  intro y hy
  exact logTest_support w X W (le_of_not_gt fun e => hy (_root_.abs_le.mp e.le))

lemma logTest_smooth {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X W : ℝ) :
    ContDiff ℝ ∞ (logTest w X W) := by
  have l : ContDiff ℝ ∞ (fun y => (logWindow y:ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun _ => complex_lift logWindow_smooth.contDiffAt
  exact l.mul (hw.comp (by fun_prop : ContDiff ℝ ∞ (fun y : ℝ => W*Real.exp (32*y)/X)))

def logSchwartz {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X W : ℝ) : 𝓢(ℝ,ℂ) :=
  (logTest_compact w X W).toSchwartzMap (logTest_smooth hw X W)

def boxKernel {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) :=
  (𝓕 (logSchwartz hw X W)) j

theorem log_reconstruct {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X W : ℝ)
    {y : ℝ} (h : |32*y| ≤ 10*log 2) :
    HasSum (fun j : ℤ => boxKernel hw X W j * e (j*y)) (w (W*Real.exp (32*y)/X)) := by
  let F := logSchwartz hw X W
  have g := (wave_summable F y).hasSum
  rw [← F.tsum_eq_tsum_fourier,tsum_eq_single 0] at g
  · simp only [unit_wave,Int.cast_zero,add_zero] at g
    change HasSum _ (logTest w X W y) at g
    rw [logTest,logWindow_one h,Complex.ofReal_one,one_mul] at g
    exact g
  · intro j hj
    apply logTest_support
    have hy := _root_.abs_le.mp h
    rcases lt_or_gt_of_ne hj with l|l
    · have v : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      exact le_trans (by linarith [log_two_lt_d9]) (neg_le_abs _)
    · have v : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      exact le_trans (by linarith [log_two_lt_d9]) (le_abs_self _)

lemma box_log (hs : s.card ≤ 10) (hn : 0 < n)
    (a : boxArith s k f c n ≠ 0) :
    |log (n:ℝ) - log (volumeScale s k)| ≤ 10*log 2 := by
  have np : 0 < (n:ℝ) := by positivity
  have p : 0 < volumeScale s k := zero_lt_one.trans_le (volume_one _ _)
  obtain ⟨u,v⟩ := box_support a
  have r := log_le_log p u
  have t := log_le_log np v
  rw [log_mul (by positivity) np.ne', log_pow] at r
  rw [log_mul (by positivity) p.ne', log_pow] at t
  have b : (s.card:ℝ)*log 2 ≤ 10*log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (log_pos (by norm_num)).le
  exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩

lemma box_series_term {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X : ℝ) (hs : s.card ≤ 10)
    (χ : DirichletCharacter ℂ q) (hn : 0 < n) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) :
    HasSum (fun j : ℤ => (boxArith s k f c n:ℂ) * phase q n (Additive.ofMul χ,j) *
      e (-(j:ℝ)*log (volumeScale s k)/32) * boxKernel hw X (volumeScale s k) j)
      ((boxArith s k f c n:ℂ)*(χ n * w (n/X))) := by
  by_cases nz : boxArith s k f c n = 0
  · simp [nz,hasSum_zero]
  let W := volumeScale s k
  have wp : 0 < W := zero_lt_one.trans_le (volume_one _ _)
  have np : 0 < (n:ℝ) := by positivity
  let y := (log (n:ℝ) - log W)/32
  have yb : |32*y| ≤ 10*log 2 := by
    rw [show 32*y = log (n:ℝ) - log W by unfold y; ring]
    exact box_log hs hn nz
  have et : W*Real.exp (32*y) = n := by
    rw [show 32*y = log (n:ℝ) - log W by unfold y; ring,
      exp_sub,exp_log np,exp_log wp]
    field_simp
  have a := log_reconstruct hw X W yb
  rw [et] at a
  refine ((a.mul_left (χ n)).mul_left (boxArith s k f c n:ℂ)).congr_fun fun j => ?_
  have pe : e (j*y) = e (log (n:ℝ)/32*j) * e (-(j:ℝ)*log W/32) := by
    rw [← e_add]
    congr 1
    unfold y
    ring
  rw [pe]
  change (boxArith s k f c n:ℂ) * (χ n * e (log (n:ℝ)/32*j)) *
    e (-(j:ℝ)*log W/32) * boxKernel hw X W j = _
  ring

end
end GoldbachReview
