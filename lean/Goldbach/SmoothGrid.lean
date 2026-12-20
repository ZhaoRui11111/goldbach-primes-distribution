import PoissonGrid


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open scoped ArithmeticFunction.zeta

def smoothWeight (c : Cutoff) (k : ℕ) (x : ℝ) :=
  c.g (x/2^k) - c.g (2*x/2^k)

def amplitude (f : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  if f = ArithmeticFunction.log then log x else 1

def profile (q : ℕ) (c : Cutoff) (k : ℕ) (f : ArithmeticFunction ℝ) (j : ℤ) (t : ℝ) : ℂ :=
  ↑(smoothWeight c k (q*t) * amplitude f (q*t)) * e (log (q*t)/32*j)

variable {q : ℕ} [NeZero q] {c : Cutoff} {k : ℕ} {f : ArithmeticFunction ℝ} {j : ℤ}

lemma smoothLeft (x : ℝ) (h : x ≤ 2^k/2) : smoothWeight c k x = 0 := by
  have p : (0:ℝ) < 2^k := by positivity
  rw [smoothWeight,c.low _ ((div_le_iff₀ p).mpr (by linarith)),
    c.low _ ((div_le_iff₀ p).mpr (by linarith)),sub_self]

lemma smoothRight (x : ℝ) (h : 2*2^k ≤ x) : smoothWeight c k x = 0 := by
  have p : (0:ℝ) < 2^k := by positivity
  rw [smoothWeight,c.high _ ((le_div_iff₀ p).mpr (by linarith)),
    c.high _ ((le_div_iff₀ p).mpr (by linarith)),sub_self]

omit [NeZero q] in
lemma profile_left (t : ℝ) (h : (q:ℝ)*t ≤ 2^k/2) : profile q c k f j t = 0 := by
  simp only [profile, smoothLeft _ h, zero_mul, Complex.ofReal_zero]

lemma profile_compact : HasCompactSupport (profile q c k f j) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply HasCompactSupport.intro (isCompact_Icc (a := (2:ℝ)^k/2/q) (b := 2*2^k/q))
  intro t ht
  by_cases h : t < (2:ℝ)^k/2/q
  · apply profile_left
    rw [mul_comm]
    exact (lt_div_iff₀ qp).mp h |>.le
  have hu : 2*2^k/q < t := lt_of_not_ge fun b => ht ⟨le_of_not_gt h,b⟩
  have t₁ : 2*2^k ≤ (q:ℝ)*t := by rw [mul_comm (q:ℝ)]; exact ((div_lt_iff₀ qp).mp hu).le
  simp only [profile, smoothRight _ t₁, zero_mul, Complex.ofReal_zero]

lemma complex_lift {u : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => (u y : ℂ)) x :=
  (Complex.ofRealCLM.contDiff.contDiffAt).comp x h

lemma profile_smooth (hc : ContDiff ℝ ∞ c.g) :
    ContDiff ℝ ∞ (profile q c k f j) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases z : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (by positivity : (0:ℝ)<2^k/2/q)] with t h
    apply profile_left
    rw [mul_comm]
    exact ((lt_div_iff₀ qp).mp h).le
  have m : ContDiffAt ℝ ∞ (fun y : ℝ => (q:ℝ)*y) x := contDiffAt_const.mul contDiffAt_id
  have l := m.log (mul_ne_zero qp.ne' z)
  have w : ContDiffAt ℝ ∞ (fun y : ℝ => smoothWeight c k (q*y)) x :=
    (hc.contDiffAt.comp x (m.div_const _)).sub
      (hc.contDiffAt.comp x ((contDiffAt_const.mul m).div_const _))
  have b : ContDiffAt ℝ ∞ (fun y : ℝ => amplitude f (q*y)) x := by
    unfold amplitude
    split
    · exact l
    · exact contDiffAt_const
  exact (complex_lift (w.mul b)).mul
    (((contDiffAt_const.mul (complex_lift ((l.div_const 32).mul contDiffAt_const))).mul
      contDiffAt_const).cexp)

def scaled (q : ℕ) [NeZero q] (c : Cutoff) (hc : ContDiff ℝ ∞ c.g)
    (k : ℕ) (f : ArithmeticFunction ℝ) (j : ℤ) : 𝓢(ℝ, ℂ) :=
  (profile_compact (q:=q) (k:=k) (c:=c) (f:=f) (j:=j)).toSchwartzMap (profile_smooth hc)

lemma amplitude_nat (kind : f = (ζ : ArithmeticFunction ℝ) ∨ f = ArithmeticFunction.log)
    {n : ℕ} (hn : n ≠ 0) : amplitude f n = f n := by
  unfold amplitude
  split
  · rename_i h
    rw [h, ArithmeticFunction.log_apply]
  · rename_i h
    rw [kind.resolve_right h, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn]
    norm_num

/-- No sampling or interpolation hypothesis remains for the two smooth
    arithmetic inputs in the five-term decomposition. -/
theorem scaledGrid (hc : ContDiff ℝ ∞ c.g)
    (kind : f = (ζ : ArithmeticFunction ℝ) ∨ f = ArithmeticFunction.log) :
    Grid q j (c.packet f k) (scaled q c hc k f j) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  constructor
  · intro t ht
    exact profile_left _ ((mul_neg_of_pos_of_neg qp ht).le.trans (by positivity))
  · intro n
    change profile q c k f j ((n:ℝ)/q) = _
    have r := congrArg (fun y : ℂ => y * e (log n / 32 * j)) (c.packet_exact f k n)
    rw [ite_mul, zero_mul] at r
    rw [r]
    unfold profile
    rw [mul_div_cancel₀ _ qp.ne']
    by_cases h : n = 0
    · subst n
      simp [smoothLeft (k := k) 0 (by positivity)]
    · rw [amplitude_nat kind h]
      rfl

end
end GoldbachReview
