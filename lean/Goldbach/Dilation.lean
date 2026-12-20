import IntegrationSteps


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q k : ℕ} [NeZero q] {c : Cutoff} {f : ArithmeticFunction ℝ} {j s : ℤ}

/-- The real amplitude in coordinates x = original integer / 2^k. -/
def bump (c : Cutoff) (k : ℕ) (f : ArithmeticFunction ℝ) (x : ℝ) : ℂ :=
  ↑(smoothWeight c k (2^k*x) * amplitude f (2^k*x))

def dilate (r : ℝ) (a : ℝ → ℂ) (x : ℝ) := (r:ℂ)*a (r*x)

def scaleConst (q k n : ℕ) (j : ℤ) :=
  (((2:ℝ)^k/q:ℝ):ℂ) * e ((log ((2:ℝ)^k)+log n)/32*j)

def linFreq (s : ℤ) (q k n : ℕ) : ℝ := (s:ℝ)*2^k*n/q

lemma tone_eq (j : ℤ) (u t : ℝ) : tone j u t = e (log t/32*j-u*t) := by
  rw [tone,arg,e]
  push_cast
  rfl

lemma bump_zero (c : Cutoff) (k : ℕ) (f : ArithmeticFunction ℝ) (x : ℝ)
    (h : x ≤ 1/2 ∨ 2 ≤ x) : bump c k f x = 0 := by
  have m : 0 < (2:ℝ)^k := by positivity
  have hh : smoothWeight c k (2^k*x) = 0 := by
    rcases h with h|h
    · exact smoothLeft _ (by nlinarith)
    · exact smoothRight _ (by nlinarith)
  simp [bump,hh]

lemma dilate_support (c : Cutoff) (k : ℕ) (f : ArithmeticFunction ℝ) {r : ℝ}
    (hr : 1/2 ≤ r) (hu : r ≤ 1) (j : ℤ) (u : ℝ) :
    Function.support (fun x => dilate r (bump c k f) x * tone j u x) ⊆
      Set.Ioc (1/2:ℝ) 4 := by
  intro x hx
  have nz : bump c k f (r*x) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have lo : 1/2 < r*x := lt_of_not_ge fun t => nz (bump_zero c k f _ (Or.inl t))
  have up : r*x < 2 := lt_of_not_ge fun t => nz (bump_zero c k f _ (Or.inr t))
  have p : 0 < x := pos_of_mul_pos_right (by linarith : 0 < r*x) (by linarith)
  exact ⟨by nlinarith,by nlinarith⟩

lemma bump_continuous (hc : ContDiff ℝ ∞ c.g) (k : ℕ) (f : ArithmeticFunction ℝ) :
    Continuous (bump c k f) := by
  have t := (profile_smooth (q:=1) (j:=0) (k:=k) (f:=f) hc).continuous.comp
    (show Continuous (fun x : ℝ => (2:ℝ)^k*x) from continuous_const.mul continuous_id)
  simp only [Function.comp_def,profile,Nat.cast_one,one_mul,
    Int.cast_zero,mul_zero,e_zero,mul_one] at t
  exact t

lemma dilate_int (hc : ContDiff ℝ ∞ c.g) (k : ℕ) (f : ArithmeticFunction ℝ)
    (r : ℝ) (j : ℤ) (u : ℝ) :
    IntervalIntegrable (fun x => dilate r (bump c k f) x * tone j u x)
      volume (1/2:ℝ) 4 := by
  have h : Continuous (dilate r (bump c k f)) := continuous_const.mul
    ((bump_continuous hc k f).comp (continuous_const.mul continuous_id))
  apply ContinuousOn.intervalIntegrable
  rw [compact_eq]
  exact h.continuousOn.mul ((tone_continuous j u).mono fun _ h => range_pos h)

lemma scale_integral (v : ℝ → ℂ) {d : ℝ} (p : 0 < d) :
    (∫ x : ℝ, v x) = (d:ℂ) * ∫ x : ℝ, v (d*x) := by
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr p),Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ p.ne',Complex.ofReal_one,one_mul]

omit [NeZero q] in
lemma phase_rescale {r : ℝ} {m n : ℕ} (hp : 0 < r) (mp : 0 < m)
    (rel : r*m = n) {x : ℝ} (xp : 0 < x) (k : ℕ) (j s : ℤ) :
    e (-((2:ℝ)^k*r/q*x * ((s:ℝ)*m))) * e (log (2^k*(r*x))/32*j) * e (log m/32*j) =
      e ((log ((2:ℝ)^k)+log n)/32*j) * tone j (linFreq s q k n) x := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast mp
  rw [tone_eq,← e_add,← e_add,← e_add, ← rel, log_mul (by positivity) (by positivity),
    log_mul hp.ne' xp.ne', log_mul hp.ne' pm.ne']
  unfold linFreq
  rw [← rel]
  congr 1
  ring

/-- Substitution t=(2^k/q)*r*x for a positive scale ratio r=n/m.
    The right side uses the same oscillatory phase for m=n and m=n+1. -/
theorem scaled_mode (hc : ContDiff ℝ ∞ c.g) {r : ℝ} {m n : ℕ}
    (hr : 1/2 ≤ r) (hu : r ≤ 1) (mp : 0 < m) (rel : r*m=n) (k : ℕ)
    (f : ArithmeticFunction ℝ) (j s : ℤ) :
    twisted (scaled q c hc k f j) j s m = scaleConst q k n j *
      oscIntegral (dilate r (bump c k f)) j (linFreq s q k n) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have rp : 0 < r := by linarith
  let d := (2:ℝ)^k*r/q
  change 𝓕 (profile q c k f j) ((s:ℝ)*m) * _ = _
  rw [Real.fourier_real_eq_integral_exp_smul, scale_integral _ (by unfold d; positivity : 0 < d),
    oscIntegral,intervalIntegral.integral_eq_integral_of_support_subset
      (dilate_support c k f hr hu _ _), ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have t : (q:ℝ)*(d*x) = 2^k*(r*x) := by unfold d; field_simp
  have expEq : Complex.exp (↑(-2*π*(d*x)*((s:ℝ)*m)) * Complex.I) =
      e (-(d*x*((s:ℝ)*m))) := by
    rw [e]
    push_cast
    congr 1
    ring
  simp only [smul_eq_mul,expEq,profile,t,dilate,bump,scaleConst]
  by_cases xp : 0 < x
  · have phaseId := phase_rescale (q:=q) rp mp rel xp k j s
    calc
      _ = ((d:ℂ) * ↑(smoothWeight c k (2^k*(r*x))*amplitude f (2^k*(r*x)))) *
          (e (-(d*x*((s:ℝ)*m))) * e (log (2^k*(r*x))/32*j) * e (log m/32*j)) := by ring
      _ = _ := by
        rw [show d = (2:ℝ)^k*r/q from rfl,phaseId]
        push_cast
        ring
  · have low : 2^k*(r*x) ≤ 2^k/2 := (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) (mul_nonpos_of_nonneg_of_nonpos rp.le (le_of_not_gt xp))).trans
          (by positivity)
    simp [smoothLeft _ low]

end
end GoldbachReview
