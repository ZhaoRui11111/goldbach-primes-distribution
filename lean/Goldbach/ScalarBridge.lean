import WeightControl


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


variable {q k : ℕ} [NeZero q] {c : Cutoff} {f : ArithmeticFunction ℝ}

def adjRatio (n : ℕ) : ℝ := (n:ℝ)/(n+1)
def adjDiff (n : ℕ) (a : ℝ → ℂ) (x : ℝ) := dilate (adjRatio n) a x - a x

lemma adjRange {n : ℕ} (hn : 1 ≤ n) : 1/2 ≤ adjRatio n ∧ adjRatio n ≤ 1 := by
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold adjRatio
  exact ⟨(le_div_iff₀ (by positivity)).2 (by linarith),
    (div_le_iff₀ (by positivity)).2 (by linarith)⟩

lemma dilate_one (a : ℝ → ℂ) : dilate 1 a = a := by ext; simp [dilate]

lemma twisted_base (hc : ContDiff ℝ ∞ c.g) (k : ℕ) (f : ArithmeticFunction ℝ)
    (j s : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    twisted (scaled q c hc k f j) j s n =
      scaleConst q k n j * oscIntegral (bump c k f) j (linFreq s q k n) := by
  simpa only [dilate_one] using scaled_mode (q:=q) hc (m:=n) (n:=n) (r:=1)
    (by norm_num) le_rfl hn (one_mul _) k f j s

/-- Rescale the adjacent mode before subtracting. Both integrals then have
    the same oscillatory phase, including the constant outside the integral. -/
lemma twisted_diff (hc : ContDiff ℝ ∞ c.g) (k : ℕ) (f : ArithmeticFunction ℝ)
    (j s : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    twisted (scaled q c hc k f j) j s (n+1) - twisted (scaled q c hc k f j) j s n =
      scaleConst q k n j * oscIntegral (adjDiff n (bump c k f)) j (linFreq s q k n) := by
  obtain ⟨l,r⟩ := adjRange hn
  have rel : adjRatio n * ((n+1:ℕ):ℝ) = n := by
    rw [adjRatio,Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ (by positivity)]
  rw [scaled_mode (q:=q) hc l r (Nat.succ_pos n) rel k f j s,twisted_base hc k f j s hn,←mul_sub]
  have w := dilate_int hc k f 1 j (linFreq s q k n)
  rw [dilate_one] at w
  unfold oscIntegral
  rw [← intervalIntegral.integral_sub (dilate_int hc k f (adjRatio n) j (linFreq s q k n)) w]
  simp only [adjDiff,sub_mul]

lemma scaled_bound {a : ℝ → ℂ} {D : ℝ} (w : Smooth3 a D) (k n : ℕ)
    (j s : ℤ) (hs : s=1 ∨ s= -1) :
    √(q:ℝ)*‖scaleConst q k n j * oscIntegral a j (linFreq s q k n)‖ ≤
      envelope (2^k) ((q:ℝ)*hScale j) (10982400*D) n := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hp := hScale_pos j
  have ab : |linFreq s q k n| = 2^k*n/(q:ℝ) := by
    have se : |(s:ℝ)| = 1 := by rcases hs with rfl|rfl <;> norm_num
    rw [linFreq,abs_div,abs_mul,abs_mul,se,one_mul,abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  rw [norm_mul,scaleConst,norm_mul,norm_e,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w.decay j _)
    (by positivity)) (by positivity)).trans_eq ?_
  rw [ab,envelope,Real.sqrt_mul (by positivity),div_div]
  field_simp
  rw [Real.sq_sqrt qp.le]

theorem oscillation_of_smooth3 {D : ℝ} (hc : ContDiff ℝ ∞ c.g)
    (a₀ : Smooth3 (bump c k f) D)
    (diff : ∀ n : ℕ, 1 ≤ n → Nonempty (Smooth3 (adjDiff n (bump c k f)) (D/n)))
    (j s : ℤ) (hs : s=1 ∨ s= -1) :
    Oscillation (scaled q c hc k f j) j s q (hScale j) (2^k) (10982400*D) := by
  constructor
  · intro n hn
    rw [twisted_base hc k f j s hn]
    exact scaled_bound a₀ k n j s hs
  · intro n hn
    rw [twisted_diff hc k f j s hn]
    obtain ⟨w⟩ := diff n hn
    exact (scaled_bound w k n j s hs).trans_eq (by unfold envelope; ring)

end
end GoldbachReview
