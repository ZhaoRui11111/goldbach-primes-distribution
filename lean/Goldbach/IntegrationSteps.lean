import LogPhase


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.ExponentialSums
open MeasureTheory


/-- The log part of the logarithmic derivative. The linear frequency
    is kept outside the transfer operator. -/
def logSlope (j : ℤ) (x : ℝ) : ℂ := (↑(argD j 0 x) : ℂ) * Complex.I
def freq (u : ℝ) := ((2*π*u:ℝ):ℂ) * Complex.I
def transfer (j : ℤ) (a d : ℝ → ℂ) (x : ℝ) := d x + a x * logSlope j x

structure Weight (a d : ℝ → ℂ) : Prop where
  slope : ∀ x ∈ compactRange, HasDerivAt a (d x) x
  cont : ContinuousOn d compactRange

structure Vanish (a : ℝ → ℂ) : Prop where
  left : a (1/2) = 0
  right : a 4 = 0

variable {a d : ℝ → ℂ} {j : ℤ} {B : ℝ}

lemma Weight.continuous (w : Weight a d) : ContinuousOn a compactRange :=
  fun x hx => (w.slope x hx).continuousAt.continuousWithinAt

lemma compact_eq : Set.uIcc (1/2:ℝ) 4 = compactRange := Set.uIcc_of_le (by norm_num)

lemma Weight.integrable (w : Weight a d) (j : ℤ) (u : ℝ) :
    IntervalIntegrable (fun x => a x * tone j u x) volume (1/2:ℝ) 4 := by
  apply ContinuousOn.intervalIntegrable
  rw [compact_eq]
  exact w.continuous.mul ((tone_continuous j u).mono (fun _ h => range_pos h))

theorem transfer_ibp (j : ℤ) (u : ℝ) (w : Weight a d) (z : Vanish a) :
    oscIntegral (transfer j a d) j u = freq u * oscIntegral a j u := by
  let T (x : ℝ) := tone j u x * ((argD j u x:ℂ)*Complex.I)
  have dt (x : ℝ) (hx : x ∈ compactRange) := tone_deriv j u (range_pos hx)
  have ct : ContinuousOn T compactRange := fun x hx =>
    ((dt x hx).continuousAt.mul
      ((Complex.continuous_ofReal.continuousAt.comp
        (arg_second j u (range_pos hx)).continuousAt).mul continuousAt_const)).continuousWithinAt
  have h := intervalIntegral.integral_deriv_mul_eq_sub (u:=a) (u':=d) (v:=tone j u)
    (v':=T) (a := (1/2:ℝ)) (b:=4)
    (by rw [compact_eq]; exact w.slope) (by rw [compact_eq]; exact dt)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) w.cont)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ct)
  rw [z.left,z.right,zero_mul,zero_mul,sub_zero] at h
  have it : IntervalIntegrable (fun x => d x * tone j u x + a x * T x) volume (1/2:ℝ) 4 := by
    apply ContinuousOn.intervalIntegrable
    rw [compact_eq]
    exact (w.cont.mul ((tone_continuous j u).mono fun _ h => range_pos h)).add (w.continuous.mul ct)
  have l := (w.integrable j u).const_mul (freq u)
  unfold oscIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ ((intervalIntegral.integral_add it l).trans ?_)
  · refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [transfer,logSlope,argD,T,freq]
    push_cast
    ring
  · rw [h,zero_add]

/-- Local regularity and sup bounds for the two integrations by parts.
    No integral or Fourier estimates are fields. -/
structure Twice (a : ℝ → ℂ) (j : ℤ) (B : ℝ) where
  d : ℝ → ℂ
  d₁ : ℝ → ℂ
  d₂ : ℝ → ℂ
  w : Weight a d
  first : Weight (transfer j a d) d₁
  second : Weight (transfer j (transfer j a d) d₁) d₂
  zero : Vanish a
  zero₁ : Vanish (transfer j a d)
  slope : ∀ x ∈ compactRange, ‖d x‖ ≤ B
  top₂ : ‖transfer j (transfer j a d) d₁ 4‖ ≤ B*(hScale j:ℝ)^2
  slope₂ : ∀ x ∈ compactRange, ‖d₂ x‖ ≤ B*(hScale j:ℝ)^2

lemma freq_norm (u : ℝ) : |u| ≤ ‖freq u‖ := by
  rw [freq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three])

lemma Twice.high (t : Twice a j B) (bp : 0 ≤ B) (u : ℝ) :
    |u|^2 * ‖oscIntegral a j u‖ ≤ 1280*(B*(hScale j:ℝ)^2)/√(hScale j:ℝ) := by
  have b := weighted_tone (by positivity : 0 ≤ B*(hScale j:ℝ)^2)
    t.second.slope t.second.cont t.top₂ t.slope₂ j u
  rw [transfer_ibp _ _ t.first t.zero₁,transfer_ibp _ _ t.w t.zero,
    norm_mul,norm_mul,← mul_assoc,← sq] at b
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (freq_norm u) 2)
    (norm_nonneg _)).trans b

/-- Stationary and nonstationary estimates in one inequality, with the
    factor (1+|u|/U)^(-2) required for the sum over frequencies. -/
theorem Twice.decay (t : Twice a j B) (bp : 0 ≤ B) (u : ℝ) :
    ‖oscIntegral a j u‖ ≤ 5120*B/(√(hScale j:ℝ)*(1+|u|/(hScale j:ℝ))^2) := by
  let U : ℝ := hScale j
  have p : 0 < U := hScale_pos j
  have r : 0 < √U := sqrt_pos.mpr p
  have x := weighted_tone bp t.w.slope t.w.cont (by rw [t.zero.right,norm_zero]; exact bp)
    t.slope j u
  have y := t.high bp u
  let v := ‖oscIntegral a j u‖
  have vp : 0 ≤ v := norm_nonneg _
  have k : v*√U ≤ 1280*B := (le_div_iff₀ r).mp x
  have l : |u|^2*v*√U ≤ 1280*(B*U^2) := (le_div_iff₀ r).mp y
  have m : v*(√U*(1+|u|/U)^2) ≤ 5120*B := by
    have aux : (U+|u|)^2 ≤ 2*(U^2+|u|^2) := by nlinarith [sq_nonneg (U-|u|)]
    have g := mul_le_mul_of_nonneg_left aux (mul_nonneg vp r.le)
    have f := mul_le_mul_of_nonneg_right k (sq_nonneg U)
    field_simp
    linarith only [g,l,f]
  exact (le_div_iff₀ (show 0 < √U*(1+|u|/U)^2 by positivity)).mpr m

end
end GoldbachReview
