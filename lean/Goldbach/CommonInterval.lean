import CommonMass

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


def firstIndex (s : Finset ℕ) (k : ℕ → ℕ) := ⌈volumeScale s k / 2^s.card⌉₊
def lastIndex (s : Finset ℕ) (k : ℕ → ℕ) := ⌈boxCap s k⌉₊

lemma first_pos (s : Finset ℕ) (k : ℕ → ℕ) : 0 < firstIndex s k :=
  Nat.ceil_pos.mpr (div_pos (zero_lt_one.trans_le (volume_one _ _)) (by positivity))

lemma endpoints (s : Finset ℕ) (k : ℕ → ℕ) : firstIndex s k ≤ lastIndex s k := by
  have p := zero_le_one.trans (volume_one s k)
  have t : 1 ≤ (2:ℝ)^s.card := one_le_pow₀ (by norm_num)
  exact Nat.ceil_mono ((div_le_self p t).trans (le_mul_of_one_le_left p t))

lemma last_le_cap (s : Finset ℕ) (k : ℕ → ℕ) :
    (lastIndex s k:ℝ) ≤ 2*boxCap s k := by
  have p := cap_ge s k
  exact (Nat.ceil_lt_add_one (zero_le_one.trans p)).le.trans (by linarith)

lemma last_scale (hs : s.card ≤ 10) (k : ℕ → ℕ) :
    (lastIndex s k:ℝ) ≤ 2048*volumeScale s k := by
  have p := zero_le_one.trans (volume_one s k)
  have h : (2:ℝ)^s.card ≤ 1024 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs).trans (by norm_num)
  refine (last_le_cap s k).trans ?_
  rw [boxCap,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) p

theorem interval_width (hs : s.card ≤ 10) (k : ℕ → ℕ) :
    log (lastIndex s k) - log (firstIndex s k) ≤ 16 := by
  have l : (0:ℝ) < firstIndex s k := by exact_mod_cast first_pos s k
  have z : (0:ℝ) < lastIndex s k := l.trans_le (Nat.cast_le.mpr (endpoints s k))
  have u : (2:ℝ)^s.card ≤ 1024 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs).trans (by norm_num)
  have hl : volumeScale s k ≤ (firstIndex s k:ℝ) * 1024 :=
    ((div_le_iff₀ (by positivity : (0:ℝ) < 2^s.card)).mp
      (Nat.le_ceil _)).trans (mul_le_mul_of_nonneg_left u l.le)
  have big : (lastIndex s k:ℝ) ≤ firstIndex s k * 2^21 := by linarith [last_scale hs k]
  have h := log_le_log z big
  rw [log_mul l.ne' (by positivity),log_pow] at h
  push_cast at h
  linarith [log_two_lt_d9]

def sourceEval (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (z : SourcePoint) :=
  ∏ i ∈ s, (packets c f k i).eval (q:=z.1.1) (Additive.ofMul z.1.2,z.2)

lemma sourceEval_eq (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (z : SourcePoint) :
    sourceEval s k f c z =
    ∑ n ∈ Icc (firstIndex s k) (lastIndex s k), commonCoeffs s k f c n * sourcePhase n z := by
  rw [sourceEval,← box_transform (N:=lastIndex s k) _ (Nat.le_ceil _),sampleTransform,
    weightedSum_apply]
  symm
  refine sum_subset_zero_on_sdiff (Icc_subset_Icc_left (first_pos s k)) ?_ (fun n _ => rfl)
  intro n hn
  have e : boxArith s k f c n = 0 := by
    by_contra p
    have l : firstIndex s k ≤ n := Nat.ceil_le.mpr
      ((div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (box_support p).1))
    exact (mem_sdiff.mp hn).2 (mem_Icc.mpr ⟨l,(mem_Icc.mp (mem_sdiff.mp hn).1).2⟩)
  rw [e,Complex.ofReal_zero,zero_mul]

theorem sparse_box_sieve {J : ℕ} {D : ℝ} {W : Finset SourcePoint} (b : SourceBox W J D)
    (hs : s.card ≤ 10) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :
    (∑ z ∈ W, ‖sourceEval s k f c z‖^2) ≤
      sparseCost (lastIndex s k) J D W * lineMass (commonCoeffs s k f c) (lastIndex s k) := by
  simp_rw [sourceEval_eq]
  refine (sparse_sieve b (first_pos s k) (endpoints s k) (interval_width hs k) _).trans ?_
  have dp := b.d1
  have lg := log_nonneg (by linarith : 1 ≤ 2*D)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_left (first_pos s k)) (by intros; positivity))
    (by unfold sparseCost; positivity)

end
end GoldbachReview
