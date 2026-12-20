import Conjectures.EmberEdisonNumberTheory.LixiangVanDerCorput.AnalyticNumberTheory.ExponentialSums.VanDerCorput
import G05Poisson

/-! # 06　振荡估计

控制对数相位、相邻频率、零频与截断权重。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace GoldbachReview

open Finset
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods

section
open LixiangAnalyticNumberTheory.ExponentialSums
open MeasureTheory

/-! ### LogPhase -/

def arg (j : ℤ) (u x : ℝ) := 2*π*((log x/32)*j-u*x)
def argD (j : ℤ) (u x : ℝ) := 2*π*(x⁻¹/32*j-u)
def argDD (j : ℤ) (x : ℝ) := 2*π*((-1/x^2)/32*j)
def tone (j : ℤ) (u x : ℝ) := Complex.exp ((arg j u x : ℂ)*Complex.I)
def compactRange := Set.Icc (1/2:ℝ) 4

lemma range_pos {x : ℝ} (h : x ∈ compactRange) : 0 < x := by linarith [h.1]

lemma arg_deriv (j : ℤ) (u : ℝ) {x : ℝ} (p : 0 < x) :
    HasDerivAt (arg j u) (argD j u x) x := by
  have t := ((((Real.hasDerivAt_log p.ne').div_const 32).mul_const (j:ℝ)).sub
    ((hasDerivAt_id' x).const_mul u)).const_mul (2*π)
  rw [mul_one] at t
  exact t

lemma arg_second (j : ℤ) (u : ℝ) {x : ℝ} (p : 0 < x) :
    HasDerivAt (argD j u) (argDD j x) x := by
  exact (((((hasDerivAt_id' x).inv p.ne').div_const 32).mul_const (j:ℝ)).sub_const u).const_mul (2*π)

lemma tone_deriv (j : ℤ) (u : ℝ) {x : ℝ} (p : 0 < x) :
    HasDerivAt (tone j u) (tone j u x * ((argD j u x:ℂ) * Complex.I)) x :=
  ((arg_deriv j u p).ofReal_comp.mul_const Complex.I).cexp

lemma tone_continuous (j : ℤ) (u : ℝ) :
    ContinuousOn (tone j u) (Set.Ioi 0) :=
  fun _ h => (tone_deriv j u h).continuousAt.continuousWithinAt

lemma tone_unit (j : ℤ) (u x : ℝ) : ‖tone j u x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma hScale_pos (j : ℤ) : 0 < (hScale j:ℝ) := by
  exact_mod_cast (Nat.one_le_pow (hLevel j) 2 (by decide))

lemma curvature {j : ℤ} (h : j ≠ 0) {x : ℝ} (hx : x ∈ compactRange) :
    (hScale j:ℝ)/1024 ≤ |argDD j x| := by
  have xp := range_pos hx
  have hi : hScale j ≤ j.natAbs := by
    have t := (hScale_range j).1
    omega
  have v : (hScale j:ℝ) ≤ |(j:ℝ)| := by
    have ht : (hScale j:ℝ) ≤ j.natAbs := by exact_mod_cast hi
    simpa using ht
  have y : x^2 ≤ 16 := by nlinarith [hx.2]
  have a : (hScale j:ℝ)*x^2 ≤ |(j:ℝ)| * 16 :=
    mul_le_mul v y (sq_nonneg _) (abs_nonneg _)
  rw [argDD,abs_mul,abs_mul _ (j:ℝ),abs_div,abs_div,abs_neg,abs_one,abs_of_pos (by positivity :
      (0:ℝ) < 2*π), abs_of_pos (by norm_num : (0:ℝ)<32),abs_of_pos (by positivity : 0<x^2)]
  field_simp
  nlinarith [pi_gt_three,abs_nonneg (j:ℝ)]

/-- Uniformly in the linear frequency, including the stationary point.
    At height zero use the length of the support. -/
theorem tone_prefix (j : ℤ) (u : ℝ) {b : ℝ} (hb : b ∈ compactRange) :
    ‖∫ x in (1/2:ℝ)..b, tone j u x‖ ≤ 256 / √(hScale j:ℝ) := by
  by_cases h : j = 0
  · subst j
    have b1 := hb.1
    have t := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/2:ℝ)) (b:=b)
      (f := tone 0 u) (C:=1) (fun x _ => (tone_unit 0 u x).le)
    have e : hScale 0 = 1 := by decide
    rw [e,Nat.cast_one,sqrt_one]
    rw [abs_of_nonneg (by linarith : 0 ≤ b-1/2)] at t
    linarith [hb.2]
  have sub : Set.Icc (1/2:ℝ) b ⊆ compactRange := Set.Icc_subset_Icc_right hb.2
  have c : ContinuousOn (argDD j) (Set.Icc (1/2:ℝ) b) := by
    unfold argDD
    apply continuousOn_const.mul
    apply ContinuousOn.mul _ continuousOn_const
    apply ContinuousOn.div_const
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (range_pos (sub hx)).ne')
  have hp := hScale_pos j
  have t := vanDerCorput_integral_second_deriv hb.1
    (show 0 < (hScale j:ℝ)/1024 by positivity)
    (fun _ hx => arg_deriv j u (range_pos (sub hx)))
    (fun _ hx => arg_second j u (range_pos (sub hx))) c (fun _ hx => curvature h (sub hx))
  rw [sqrt_div hp.le,show √(1024:ℝ) = 32 by rw [show (1024:ℝ)=32^2 by norm_num, sqrt_sq (by norm_num)]] at t
  exact t.trans_eq (by ring)

def oscIntegral (a : ℝ → ℂ) (j : ℤ) (u : ℝ) :=
  ∫ x in (1/2:ℝ)..4, a x * tone j u x

/-- An unweighted derivative test extended to complex amplitudes. -/
theorem weighted_tone {a d : ℝ → ℂ} {B : ℝ} (bp : 0 ≤ B)
    (der : ∀ x ∈ compactRange, HasDerivAt a (d x) x)
    (cont : ContinuousOn d compactRange)
    (top : ‖a 4‖ ≤ B) (db : ∀ x ∈ compactRange, ‖d x‖ ≤ B)
    (j : ℤ) (u : ℝ) :
    ‖oscIntegral a j u‖ ≤ 1280*B/√(hScale j:ℝ) := by
  let V (y : ℝ) := ∫ x in (1/2:ℝ)..y, tone j u x
  have eq : Set.uIcc (1/2:ℝ) 4 = compactRange := Set.uIcc_of_le (by norm_num)
  have h := tone_continuous j u
  have localC := h.mono (show compactRange ⊆ Set.Ioi 0 from fun _ hx => range_pos hx)
  have dv : ∀ y ∈ compactRange, HasDerivAt V (tone j u y) y := by
    intro y hy
    exact intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hy.1 (localC.mono (Set.Icc_subset_Icc_right hy.2)))
      (h.stronglyMeasurableAtFilter isOpen_Ioi y (range_pos hy))
      (tone_deriv j u (range_pos hy)).continuousAt
  have ib := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1/2:ℝ)) (b:=4)
    (u:=a) (u':=d) (v:=V) (v':=tone j u)
    (by rwa [eq]) (by rwa [eq]) (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) cont)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) localC)
  have va : V (1/2) = 0 := by simp [V]
  rw [va,mul_zero,sub_zero] at ib
  have main : ‖a 4 * V 4‖ ≤ B*(256/√(hScale j:ℝ)) := by
    rw [norm_mul]
    exact mul_le_mul top (tone_prefix j u (show (4:ℝ) ∈ compactRange by
      constructor <;> norm_num)) (norm_nonneg _) bp
  have rem := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/2:ℝ)) (b:=4)
    (f := fun x => d x * V x) (C:=B*(256/√(hScale j:ℝ))) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at hx
      have hx' : x ∈ compactRange := ⟨hx.1.le,hx.2⟩
      rw [norm_mul]
      exact mul_le_mul (db x hx') (tone_prefix j u hx') (norm_nonneg _) bp)
  rw [oscIntegral,ib]
  refine (norm_sub_le ..).trans ((add_le_add main rem).trans ?_)
  have p : 0 < √(hScale j:ℝ) := sqrt_pos.mpr (hScale_pos j)
  rw [abs_of_pos (by norm_num : (0:ℝ)<4-1/2)]
  field_simp
  linarith

/-! ### IntegrationSteps -/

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

section
open MeasureTheory
variable {q k : ℕ} [NeZero q] {c : Cutoff} {f : ArithmeticFunction ℝ} {j s : ℤ}

/-! ### Dilation -/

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

section
open LixiangAnalyticNumberTheory.DirichletLFunctions
open MeasureTheory

/-! ### SlopeBounds -/

def kappa (j : ℤ) : ℂ := ((2*π/32*j:ℝ):ℂ)*Complex.I
def slopeOne (j : ℤ) (x : ℝ) := kappa j * (↑(-(x⁻¹)^2:ℝ):ℂ)
def slopeTwo (j : ℤ) (x : ℝ) := kappa j * (↑(2*(x⁻¹)^3:ℝ):ℂ)

lemma slope_formula (j : ℤ) : logSlope j = fun x : ℝ => kappa j * (↑(x⁻¹):ℂ) := by
  funext x
  unfold logSlope argD kappa
  push_cast
  ring

lemma height_one (j : ℤ) : 1 ≤ (hScale j:ℝ) := by
  exact_mod_cast Nat.one_le_pow (hLevel j) 2 (by decide)

lemma kappa_bound (j : ℤ) : ‖kappa j‖ ≤ (hScale j:ℝ) := by
  have b : j.natAbs ≤ 2*hScale j := (le_max_right 1 j.natAbs).trans (hScale_range j).2.le
  have c : (j.natAbs:ℝ) ≤ 2*(hScale j:ℝ) := by exact_mod_cast b
  have t : |(j:ℝ)| ≤ 2*(hScale j:ℝ) := by simpa using c
  rw [kappa,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<2*π/32)]
  nlinarith [pi_lt_four,abs_nonneg (j:ℝ),height_one j]

lemma slope_one (j : ℤ) {x : ℝ} (hx : x ∈ compactRange) :
    HasDerivAt (logSlope j) (slopeOne j x) x := by
  rw [slope_formula,slopeOne]
  have h := (hasDerivAt_id' x).inv (range_pos hx).ne'
  convert h.ofReal_comp.const_mul (kappa j) using 1
  push_cast
  ring

lemma slope_two (j : ℤ) {x : ℝ} (hx : x ∈ compactRange) :
    HasDerivAt (slopeOne j) (slopeTwo j x) x := by
  have h := (((hasDerivAt_id' x).inv (range_pos hx).ne').pow 2).neg
  convert h.ofReal_comp.const_mul (kappa j) using 1
  · rfl
  unfold slopeTwo
  simp only [Pi.inv_apply,Nat.reduceSub,pow_one]
  push_cast
  ring

lemma slope_cont (j : ℤ) : ContinuousOn (slopeTwo j) compactRange := by
  unfold slopeTwo
  apply continuousOn_const.mul
  apply Complex.continuous_ofReal.comp_continuousOn
  exact continuousOn_const.mul ((continuousOn_id.inv₀ (fun x hx => (range_pos hx).ne')).pow 3)

theorem slope_bounds (j : ℤ) {x : ℝ} (hx : x ∈ compactRange) :
    ‖logSlope j x‖ ≤ 16*(hScale j:ℝ) ∧ ‖slopeOne j x‖ ≤ 16*(hScale j:ℝ) ∧
    ‖slopeTwo j x‖ ≤ 16*(hScale j:ℝ) := by
  have p := range_pos hx
  have u : x⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ p]; linarith [hx.1]
  have upper (y : ℝ) (h : |y| ≤ 16) :
      ‖kappa j * (y:ℂ)‖ ≤ 16*(hScale j:ℝ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm (16:ℝ)]
    exact mul_le_mul (kappa_bound j) h (abs_nonneg _) (by positivity)
  rw [slope_formula,slopeOne,slopeTwo]
  refine ⟨upper _ ?_,upper _ ?_,upper _ ?_⟩
  · rw [abs_of_pos (by positivity)]; linarith
  · rw [abs_neg,abs_of_pos (by positivity)]
    linarith [pow_le_pow_left₀ (inv_pos.mpr p).le u 2]
  · rw [abs_of_pos (by positivity)]
    linarith [pow_le_pow_left₀ (inv_pos.mpr p).le u 3]

/-! ### WeightControl -/

structure Smooth3 (a : ℝ → ℂ) (D : ℝ) where
  d : ℝ → ℂ
  b : ℝ → ℂ
  c : ℝ → ℂ
  w : Weight a d
  w₁ : Weight d b
  w₂ : Weight b c
  z : Vanish a
  z₁ : Vanish d
  bounds : ∀ x ∈ compactRange, ‖a x‖ ≤ D ∧ ‖d x‖ ≤ D ∧ ‖b x‖ ≤ D ∧ ‖c x‖ ≤ D

variable {a : ℝ → ℂ} {D : ℝ}

/-- Derivatives of the transferred amplitude up to the second order. -/
def stepD (j : ℤ) (a d b : ℝ → ℂ) (x : ℝ) :=
  b x + (d x * logSlope j x + a x * slopeOne j x)

def stepDD (j : ℤ) (a d b c : ℝ → ℂ) (x : ℝ) :=
  c x + ((b x * logSlope j x + d x * slopeOne j x) +
    (d x * slopeOne j x + a x * slopeTwo j x))

lemma stepD_weight (j : ℤ) {d b : ℝ → ℂ} (w : Weight a d) (v : Weight d b) :
    Weight (transfer j a d) (stepD j a d b) := by
  constructor
  · intro x hx
    exact (v.slope x hx).add ((w.slope x hx).mul (slope_one j hx))
  · exact v.cont.add ((w.cont.mul (fun _ h => (slope_one j h).continuousAt.continuousWithinAt)).add
      (w.continuous.mul (fun _ h => (slope_two j h).continuousAt.continuousWithinAt)))

lemma stepDD_weight (j : ℤ) (w : Smooth3 a D) :
    Weight (stepD j a w.d w.b) (stepDD j a w.d w.b w.c) := by
  constructor
  · intro x hx
    exact (w.w₂.slope x hx).add (((w.w₁.slope x hx).mul (slope_one j hx)).add
      ((w.w.slope x hx).mul (slope_two j hx)))
  · have g : ContinuousOn (logSlope j) compactRange :=
      fun _ h => (slope_one j h).continuousAt.continuousWithinAt
    have h : ContinuousOn (slopeOne j) compactRange :=
      fun _ hx => (slope_two j hx).continuousAt.continuousWithinAt
    exact w.w₂.cont.add (((w.w₁.cont.mul g).add (w.w.cont.mul h)).add
      ((w.w.cont.mul h).add (w.w.continuous.mul (slope_cont j))))

lemma stepD_bound (j : ℤ) {d b : ℝ → ℂ} {x : ℝ} (hx : x ∈ compactRange)
    (u : ‖a x‖ ≤ D) (v : ‖d x‖ ≤ D) (w : ‖b x‖ ≤ D) :
    ‖stepD j a d b x‖ ≤ 33*D*(hScale j:ℝ) := by
  obtain ⟨s,t,_⟩ := slope_bounds j hx
  have dp := (norm_nonneg _).trans u
  have tr := norm_add_le (d x * logSlope j x) (a x * slopeOne j x)
  rw [norm_mul,norm_mul] at tr
  unfold stepD
  refine (norm_add_le ..).trans ?_
  have t₁ := mul_le_mul v s (norm_nonneg _) dp
  have t₂ := mul_le_mul u t (norm_nonneg _) dp
  linarith [le_mul_of_one_le_right dp (height_one j)]

lemma transfer_bound (j : ℤ) {d : ℝ → ℂ} {x : ℝ} (hx : x ∈ compactRange)
    (u : ‖a x‖ ≤ D) (v : ‖d x‖ ≤ D) :
    ‖transfer j a d x‖ ≤ 17*D*(hScale j:ℝ) := by
  have dp := (norm_nonneg _).trans u
  unfold transfer
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  have t := mul_le_mul u (slope_bounds j hx).1 (norm_nonneg _) dp
  linarith [le_mul_of_one_le_right dp (height_one j)]

lemma first_control (j : ℤ) (w : Smooth3 a D) {x : ℝ} (hx : x ∈ compactRange) :
    ‖transfer j a w.d x‖ ≤ 65*D*(hScale j:ℝ) ∧
    ‖stepD j a w.d w.b x‖ ≤ 65*D*(hScale j:ℝ) ∧
    ‖stepDD j a w.d w.b w.c x‖ ≤ 65*D*(hScale j:ℝ) := by
  obtain ⟨u,v,y,z⟩ := w.bounds x hx
  have dp := (norm_nonneg _).trans u
  have pp : 0 ≤ D*(hScale j:ℝ) := by positivity
  refine ⟨(transfer_bound j hx u v).trans (by linarith),
    (stepD_bound j hx u v y).trans (by linarith), ?_⟩
  obtain ⟨s,t,l⟩ := slope_bounds j hx
  have prod {a b : ℂ} (a₁ : ‖a‖ ≤ D) (b₁ : ‖b‖ ≤ 16*(hScale j:ℝ)) :
      ‖a*b‖ ≤ D*(16*(hScale j:ℝ)) := by
    rw [norm_mul]; exact mul_le_mul a₁ b₁ (norm_nonneg _) dp
  unfold stepDD
  have plus {a b : ℂ} {r s : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) :
      ‖a+b‖ ≤ r+s := (norm_add_le ..).trans (add_le_add ha hb)
  refine (plus z (plus (plus (prod y s) (prod v t)) (plus (prod v t) (prod u l)))).trans ?_
  linarith [le_mul_of_one_le_right dp (height_one j)]

/-- Reduces all analytic weight hypotheses to ordinary C³ bounds. -/
def Smooth3.twice (w : Smooth3 a D) (j : ℤ) : Twice a j (2145*D) := by
  let d₁ := stepD j a w.d w.b
  let d₁' := stepDD j a w.d w.b w.c
  let d₂ := stepD j (transfer j a w.d) d₁ d₁'
  have v := stepD_weight j w.w w.w₁
  have t := stepDD_weight j w
  have top : (4:ℝ) ∈ compactRange := by constructor <;> norm_num
  have dp := (norm_nonneg _).trans (w.bounds 4 top).1
  refine ⟨w.d,d₁,d₂,w.w,v,stepD_weight j v t,w.z,?_,?_,?_,?_⟩
  · exact ⟨by rw [transfer,w.z.left,w.z₁.left,zero_mul,add_zero],
      by rw [transfer,w.z.right,w.z₁.right,zero_mul,add_zero]⟩
  · exact fun x hx => (w.bounds x hx).2.1.trans (by linarith)
  · obtain ⟨u,r,_⟩ := first_control j w top
    refine (transfer_bound j top u r).trans ?_
    nlinarith [show 0 ≤ D*(hScale j:ℝ)^2 by positivity]
  · intro x hx
    obtain ⟨u,r,h⟩ := first_control j w hx
    exact (stepD_bound j hx u r h).trans_eq (by ring)

theorem Smooth3.decay (w : Smooth3 a D) (j : ℤ) (u : ℝ) :
    ‖oscIntegral a j u‖ ≤ 10982400*D/(√(hScale j:ℝ)*(1+|u|/(hScale j:ℝ))^2) := by
  have dp := (norm_nonneg _).trans (w.bounds 4 (by constructor <;> norm_num)).1
  exact ((w.twice j).decay (by positivity) u).trans_eq (by ring)

end

section
open LixiangAnalyticNumberTheory.DirichletLFunctions
open MeasureTheory
variable {q k : ℕ} [NeZero q] {c : Cutoff} {f : ArithmeticFunction ℝ}

/-! ### ScalarBridge -/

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

section
open LixiangAnalyticNumberTheory.DirichletLFunctions
open MeasureTheory

/-! ### AdjacentBounds -/

def wideRange : Set ℝ := Set.Icc (1/4) 4

def onOuter (a : ℝ → ℂ) := ∀ x : ℝ, x ≤ 1/2 ∨ 2 ≤ x → a x = 0

structure StepBound (a d : ℝ → ℂ) (D : ℝ) : Prop where
  der : ∀ x, HasDerivAt a (d x) x
  bound : ∀ x ∈ wideRange, ‖a x‖ ≤ D

structure Smooth4 (a : ℝ → ℂ) (D : ℝ) where
  d : ℝ → ℂ
  b : ℝ → ℂ
  c : ℝ → ℂ
  t : ℝ → ℂ
  d₀ : StepBound a d D
  d₁ : StepBound d b D
  d₂ : StepBound b c D
  d₃ : StepBound c t D
  last : ∀ x ∈ wideRange, ‖t x‖ ≤ D
  support : onOuter a

variable {a d b : ℝ → ℂ} {D : ℝ} {n : ℕ}

lemma onOuter.derivative (z : onOuter a) (t : StepBound a d D) : onOuter d := by
  intro x h
  rcases h with l|r
  · exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic x)
      (t.der x).hasDerivWithinAt ((hasDerivWithinAt_const x (Set.Iic x) (0:ℂ)).congr
        (fun y hy => z y (Or.inl (le_trans hy l))) (z x (Or.inl l)))
  · exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici x)
      (t.der x).hasDerivWithinAt ((hasDerivWithinAt_const x (Set.Ici x) (0:ℂ)).congr
        (fun y hy => z y (Or.inr (le_trans r hy))) (z x (Or.inr r)))

lemma wide {x : ℝ} (hx : x ∈ compactRange) : x ∈ wideRange :=
  ⟨le_trans (by norm_num) hx.1,hx.2⟩

lemma StepBound.pos (w : StepBound a d D) : 0 ≤ D :=
  (norm_nonneg _).trans (w.bound 1 (by constructor <;> norm_num))

def adjJet (n l : ℕ) (a : ℝ → ℂ) (x : ℝ) :=
  ((adjRatio n:ℝ):ℂ)^l*a (adjRatio n * x) - a x

lemma StepBound.jet_der (w : StepBound a d D) (n l : ℕ) (x : ℝ) :
    HasDerivAt (adjJet n l a) (adjJet n (l+1) d x) x := by
  have h : HasDerivAt (fun y => adjRatio n * y) (adjRatio n) x := by
    simpa using (hasDerivAt_id' x).const_mul (adjRatio n)
  have u := (((w.der _).scomp x h).const_mul ((adjRatio n:ℂ)^l)).sub (w.der x)
  simpa only [adjJet,Function.comp_def,Complex.real_smul,pow_succ,mul_assoc] using! u

lemma adjJet_bound (w : StepBound a d D) (v : ∀ x ∈ wideRange, ‖d x‖ ≤ D)
    (hn : 1 ≤ n) {l : ℕ} (hl : l ≤ 4) {x : ℝ} (hx : x ∈ compactRange) :
    ‖adjJet n l a x‖ ≤ 8*D/n := by
  let r := adjRatio n
  have dp := w.pos
  obtain ⟨h₁,h₂⟩ : 1/2 ≤ r ∧ r ≤ 1 := adjRange hn
  have xp := range_pos hx
  have xu := hx.2
  have rp : 0 ≤ r := by linarith
  have rx : r*x ≤ x := mul_le_of_le_one_left xp.le h₂
  have rxw : r*x ∈ wideRange := ⟨by nlinarith [hx.1],rx.trans xu⟩
  have mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (w.der y).hasDerivWithinAt) v (convex_Icc _ _) (wide hx) rxw
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr rx)] at mv
  have pp : ‖(r:ℂ)^l-1‖ ≤ 4*(1-r) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ rp h₂))]
    have h := one_add_mul_le_pow (by linarith : -2 ≤ r-1) l
    rw [show 1+(r-1)=r by ring] at h
    have h₃ : (l:ℝ) ≤ 4 := by exact_mod_cast hl
    nlinarith
  have nr : 1-r ≤ 1/(n:ℝ) := by
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold r adjRatio
    field_simp
    linarith
  calc
    _ = ‖((r:ℂ)^l-1)*a (r*x)+(a (r*x)-a x)‖ := by
      unfold adjJet r
      congr 1
      ring
    _ ≤ ‖((r:ℂ)^l-1)*a (r*x)‖+‖a (r*x)-a x‖ := norm_add_le _ _
    _ ≤ 4*(1-r)*D+D*(-(r*x-x)) := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul pp (w.bound _ rxw) (norm_nonneg _) (by linarith)) mv
    _ ≤ 8*D*(1-r) := by
      have h : -(r*x-x) ≤ 4*(1-r) := by nlinarith
      linarith [mul_le_mul_of_nonneg_left h dp]
    _ ≤ _ := (mul_le_mul_of_nonneg_left nr (by positivity : 0 ≤ 8*D)).trans_eq (by ring)

lemma StepBound.adjWeight (w : StepBound a d D) (v : StepBound d b D) (n l : ℕ) :
    Weight (adjJet n l a) (adjJet n (l+1) d) :=
  ⟨fun x _ => w.jet_der n l x,fun x _ => (v.jet_der n (l+1) x).continuousAt.continuousWithinAt⟩

lemma onOuter.adjVanish (z : onOuter a) (hn : 1 ≤ n) (l : ℕ) :
    Vanish (adjJet n l a) := by
  obtain ⟨r,u⟩ := adjRange hn
  constructor
  · rw [adjJet,z _ (Or.inl (by linarith)),z _ (Or.inl le_rfl),mul_zero,sub_zero]
  · rw [adjJet,z _ (Or.inr (by linarith)),z _ (Or.inr (by norm_num)),mul_zero,sub_zero]

theorem Smooth4.adjacent (w : Smooth4 a D) (hn : 1 ≤ n) :
    Nonempty (Smooth3 (adjDiff n a) (8*D/n)) := by
  have h : adjDiff n a = adjJet n 1 a := by funext x; simp [adjDiff,dilate,adjJet]
  rw [h]
  refine ⟨⟨adjJet n 2 w.d,adjJet n 3 w.b,adjJet n 4 w.c,
    w.d₀.adjWeight w.d₁ n 1,w.d₁.adjWeight w.d₂ n 2,w.d₂.adjWeight w.d₃ n 3,
    w.support.adjVanish hn 1,(w.support.derivative w.d₀).adjVanish hn 2,?_⟩⟩
  intro x hx
  exact ⟨adjJet_bound w.d₀ w.d₁.bound hn (by decide) hx,
    adjJet_bound w.d₁ w.d₂.bound hn (by decide) hx,
    adjJet_bound w.d₂ w.d₃.bound hn (by decide) hx,
    adjJet_bound w.d₃ w.last hn (by decide) hx⟩

lemma StepBound.weight (w : StepBound a d D) (v : StepBound d b D) : Weight a d :=
  ⟨fun x _ => w.der x,fun x _ => (v.der x).continuousAt.continuousWithinAt⟩

lemma onOuter.vanish (z : onOuter a) : Vanish a :=
  ⟨z _ (Or.inl le_rfl),z _ (Or.inr (by norm_num))⟩

def Smooth4.lower (w : Smooth4 a D) : Smooth3 a (8*D) := by
  have h : D ≤ 8*D := by linarith [w.d₀.pos]
  exact ⟨w.d,w.b,w.c,w.d₀.weight w.d₁,w.d₁.weight w.d₂,w.d₂.weight w.d₃,
    w.support.vanish,(w.support.derivative w.d₀).vanish,
    fun x hx => ⟨(w.d₀.bound x (wide hx)).trans h,(w.d₁.bound x (wide hx)).trans h,
      (w.d₂.bound x (wide hx)).trans h,(w.d₃.bound x (wide hx)).trans h⟩⟩

theorem oscillation_of_smooth4 {q k : ℕ} [NeZero q] {c : Cutoff} {f : ArithmeticFunction ℝ}
    (hc : ContDiff ℝ ∞ c.g) (w : Smooth4 (bump c k f) D) (j s : ℤ) (hs : s=1 ∨ s= -1) :
    Oscillation (scaled q c hc k f j) j s q (hScale j) (2^k) (10982400*(8*D)) :=
  oscillation_of_smooth3 hc w.lower (fun _ hn => w.adjacent hn) j s hs

end

section
open LixiangAnalyticNumberTheory.DirichletLFunctions
open MeasureTheory
open scoped ArithmeticFunction.zeta
variable {c : Cutoff} {a d b g : ℝ → ℂ} {D E : ℝ}

/-! ### FixedWeights -/

lemma contDeriv (h : ContDiff ℝ ∞ a) :
    (∀ x, HasDerivAt a (deriv a x) x) ∧ ContDiff ℝ ∞ (deriv a) ∧
    ∃ D : ℝ, ∀ x ∈ wideRange, ‖a x‖ ≤ D := by
  obtain ⟨p,q⟩ := contDiff_infty_iff_deriv.mp h
  exact ⟨fun x => (p x).hasDerivAt,q,
    isCompact_Icc.exists_bound_of_continuousOn h.continuous.continuousOn⟩

theorem smooth4_exists (h : ContDiff ℝ ∞ a) (z : onOuter a) :
    ∃ D : ℝ, 1 ≤ D ∧ Nonempty (Smooth4 a D) := by
  obtain ⟨p,q,A,b₀⟩ := contDeriv h
  obtain ⟨p₁,q₁,B,b₁⟩ := contDeriv q
  obtain ⟨p₂,q₂,C,b₂⟩ := contDeriv q₁
  obtain ⟨p₃,q₃,D,b₃⟩ := contDeriv q₂
  obtain ⟨_,_,E,b₄⟩ := contDeriv q₃
  let R := max 1 (max A (max B (max C (max D E))))
  refine ⟨R,le_max_left _ _,⟨⟨_,_,_,_,⟨p,?_⟩,⟨p₁,?_⟩,⟨p₂,?_⟩,⟨p₃,?_⟩,?_,z⟩⟩⟩
  all_goals intro x hx; unfold R
  · exact (b₀ x hx).trans (by simp)
  · exact (b₁ x hx).trans (by simp)
  · exact (b₂ x hx).trans (by simp)
  · exact (b₃ x hx).trans (by simp)
  · exact (b₄ x hx).trans (by simp)

def combineWeight (u : ℝ) (a b : ℝ → ℂ) (x : ℝ) := (u:ℂ)*a x + b x

lemma combine_bound {u : ℝ} (up : 0 ≤ u) {x : ℝ} (h : ‖a x‖ ≤ D) (v : ‖b x‖ ≤ E) :
    ‖combineWeight u a b x‖ ≤ u*D+E := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg up]
  exact add_le_add (mul_le_mul_of_nonneg_left h up) v

lemma StepBound.combine {u : ℝ} (up : 0 ≤ u) (h : StepBound a d D) (v : StepBound b g E) :
    StepBound (combineWeight u a b) (combineWeight u d g) (u*D+E) :=
  ⟨fun x => ((h.der x).const_mul (u:ℂ)).add (v.der x),
    fun x hx => combine_bound up (h.bound x hx) (v.bound x hx)⟩

def Smooth4.combine {u : ℝ} (up : 0 ≤ u) (w : Smooth4 a D) (v : Smooth4 b E) :
    Smooth4 (combineWeight u a b) (u*D+E) :=
  ⟨_,_,_,_,w.d₀.combine up v.d₀,w.d₁.combine up v.d₁,w.d₂.combine up v.d₂,
    w.d₃.combine up v.d₃,fun x hx => combine_bound up (w.last x hx) (v.last x hx),
    fun x hx => by rw [combineWeight,w.support x hx,v.support x hx,mul_zero,add_zero]⟩

lemma fixedSmooth (hc : ContDiff ℝ ∞ c.g) (f : ArithmeticFunction ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ Nonempty (Smooth4 (bump c 0 f) D) := by
  apply smooth4_exists _ (bump_zero _ _ _)
  have h := profile_smooth (q:=1) (k:=0) (f:=f) (j:=0) hc
  have e : bump c 0 f = profile 1 c 0 f 0 := by
    funext x
    simp only [bump,profile,Nat.cast_one,one_mul,Int.cast_zero,mul_zero,e_zero,mul_one,pow_zero]
  rw [e]
  exact h

lemma weight_scale (c : Cutoff) (k : ℕ) (x : ℝ) :
    smoothWeight c k (2^k*x) = smoothWeight c 0 x := by
  unfold smoothWeight
  rw [mul_div_cancel_left₀ _ (by positivity),pow_zero,div_one,div_one]
  congr 2
  field_simp

lemma amplitude_zeta (x : ℝ) : amplitude (ζ : ArithmeticFunction ℝ) x = 1 := by
  have ne : (ζ : ArithmeticFunction ℝ) ≠ ArithmeticFunction.log := by
    intro e
    have v := DFunLike.congr_fun e 1
    rw [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne one_ne_zero,
      ArithmeticFunction.log_apply] at v
    norm_num at v
  simp [amplitude,ne]

lemma bump_zeta (c : Cutoff) (k : ℕ) :
    bump c k (ζ : ArithmeticFunction ℝ) = bump c 0 (ζ : ArithmeticFunction ℝ) := by
  funext x
  simp only [bump,weight_scale,amplitude_zeta,pow_zero,one_mul]

lemma bump_log (c : Cutoff) (k : ℕ) :
    bump c k ArithmeticFunction.log =
      combineWeight (log (2^k:ℝ)) (bump c 0 (ζ : ArithmeticFunction ℝ))
        (bump c 0 ArithmeticFunction.log) := by
  funext x
  by_cases nz : x = 0
  · have h : x ≤ 1/2 ∨ 2 ≤ x := Or.inl (by rw [nz]; norm_num)
    rw [combineWeight,bump_zero _ _ _ _ h,bump_zero _ _ _ _ h,bump_zero _ _ _ _ h,
      mul_zero,add_zero]
  simp only [combineWeight,bump,weight_scale,amplitude_zeta,pow_zero,one_mul]
  simp only [amplitude,ite_true,log_mul (by positivity : (2:ℝ)^k ≠ 0) nz]
  push_cast
  ring

/-- The implied constant is chosen before the dyadic index. It only depends
    on the fixed cutoff and the two normalized profiles. -/
theorem uniformWeights (hc : ContDiff ℝ ∞ c.g) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ k : ℕ, ∀ f : ArithmeticFunction ℝ,
      (f = (ζ : ArithmeticFunction ℝ) ∨ f = ArithmeticFunction.log) →
      ∃ R : ℝ, R ≤ D*(1+log (2^k:ℝ)) ∧ Nonempty (Smooth4 (bump c k f) R) := by
  obtain ⟨A,ap,⟨u⟩⟩ := fixedSmooth hc ζ
  obtain ⟨B,bp,⟨v⟩⟩ := fixedSmooth hc ArithmeticFunction.log
  refine ⟨A+B,by linarith,?_⟩
  intro k f kind
  have p := log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k))
  rcases kind with rfl|rfl
  · rw [bump_zeta]
    exact ⟨A,by nlinarith,⟨u⟩⟩
  · rw [bump_log]
    exact ⟨_,by nlinarith,⟨u.combine p v⟩⟩

end

section
open LixiangAnalyticNumberTheory.DirichletLFunctions
open MeasureTheory
variable {a d b : ℝ → ℂ} {D : ℝ}

/-! ### ZeroFrequency -/

def mellinStep (a d : ℝ → ℂ) (x : ℝ) := a x + (x:ℂ)*d x
def mellinSlope (d b : ℝ → ℂ) (x : ℝ) := d x + (d x + (x:ℂ)*b x)

lemma Weight.mellin (w : Weight a d) (v : Weight d b) :
    Weight (mellinStep a d) (mellinSlope d b) := by
  constructor
  · intro x hx
    have h := (w.slope x hx).add ((hasDerivAt_id' x).ofReal_comp.mul (v.slope x hx))
    simpa only [mellinStep,mellinSlope,Complex.ofReal_one,one_mul] using! h
  · exact w.cont.add (w.cont.add (Complex.continuous_ofReal.continuousOn.mul v.cont))

lemma Weight.mellin_ibp (w : Weight a d) (z : Vanish a) (j : ℤ) :
    oscIntegral (mellinStep a d) j 0 = -freq ((j:ℝ)/32) * oscIntegral a j 0 := by
  let g (x : ℝ) := (x:ℂ)*a x
  have t : Weight g (mellinStep a d) := by
    constructor
    · intro x hx
      simpa only [g,mellinStep,Complex.ofReal_one,one_mul] using!
        (hasDerivAt_id' x).ofReal_comp.mul (w.slope x hx)
    · exact w.continuous.add (Complex.continuous_ofReal.continuousOn.mul w.cont)
  have vz : Vanish g :=
    ⟨by unfold g; rw [z.left,mul_zero],by unfold g; rw [z.right,mul_zero]⟩
  have h := transfer_ibp j 0 t vz
  rw [show freq 0 = 0 by simp [freq],zero_mul] at h
  rw [neg_mul,eq_neg_iff_add_eq_zero]
  refine Eq.trans ?_ h
  have c : ContinuousOn (tone j 0) compactRange :=
    (tone_continuous j 0).mono fun _ h => range_pos h
  have it : IntervalIntegrable (fun x => mellinStep a d x * tone j 0 x) volume (1/2:ℝ) 4 := by
    apply ContinuousOn.intervalIntegrable
    rw [compact_eq]
    exact t.cont.mul c
  unfold oscIntegral
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add it ((w.integrable j 0).const_mul _)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [compact_eq] at hx
  have xp := range_pos hx
  have nz : (x:ℂ) ≠ 0 := by exact_mod_cast xp.ne'
  simp only [transfer,g,logSlope,argD,freq]
  push_cast
  field_simp
  ring

lemma zero_plain (dp : 0 ≤ D) (w : ∀ x ∈ compactRange, ‖a x‖ ≤ D) (j : ℤ) :
    ‖oscIntegral a j 0‖ ≤ 4*D := by
  have r := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/2:ℝ)) (b:=4)
    (f:=fun x => a x * tone j 0 x) (C:=D) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at hx
      rw [norm_mul,tone_unit,mul_one]
      exact w x ⟨hx.1.le,hx.2⟩)
  exact r.trans (by norm_num; linarith)

theorem Smooth3.zero_decay (w : Smooth3 a D) (j : ℤ) :
    ‖oscIntegral a j 0‖ ≤ 262144*D/(1+|(j:ℝ)|)^2 := by
  have dp := (norm_nonneg _).trans (w.bounds 4 (by constructor <;> norm_num)).1
  have first := zero_plain dp (fun x hx => (w.bounds x hx).1) j
  have m := w.w.mellin w.w₁
  have vz : Vanish (mellinStep a w.d) :=
    ⟨by rw [mellinStep,w.z.left,w.z₁.left,mul_zero,add_zero],
     by rw [mellinStep,w.z.right,w.z₁.right,mul_zero,add_zero]⟩
  have h : ∀ x ∈ compactRange,
      ‖mellinStep (mellinStep a w.d) (mellinSlope w.d w.b) x‖ ≤ 29*D := by
    intro x hx
    obtain ⟨A,B,C,_⟩ := w.bounds x hx
    have xu : ‖(x:ℂ)‖ ≤ 4 := by rw [Complex.norm_real,Real.norm_of_nonneg (range_pos hx).le]; exact hx.2
    have aux {v : ℂ} {E : ℝ} (p : ‖v‖ ≤ E) : ‖(x:ℂ)*v‖ ≤ 4*E := by
      rw [norm_mul]
      exact mul_le_mul xu p (norm_nonneg _) (by norm_num)
    unfold mellinStep mellinSlope
    refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add A (aux B)))
      (aux ((norm_add_le ..).trans (add_le_add B
        ((norm_add_le ..).trans (add_le_add B (aux C))))))).trans_eq (by ring))
  have t := zero_plain (by positivity) h j
  rw [m.mellin_ibp vz,w.w.mellin_ibp w.z,norm_mul,norm_mul,norm_neg,←mul_assoc,←sq] at t
  have l := freq_norm ((j:ℝ)/32)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 32)] at l
  have up : (1+|(j:ℝ)|)^2 ≤ 2+2048*‖freq ((j:ℝ)/32)‖^2 := by
    nlinarith [sq_nonneg (1-|(j:ℝ)|),sq_le_sq₀ (abs_nonneg (j:ℝ))
      (show 0 ≤ 32*‖freq ((j:ℝ)/32)‖ by positivity) |>.mpr (by linarith)]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left up (norm_nonneg (oscIntegral a j 0)),first,t,dp]

/-- The Mellin main term is the actual zero Fourier mode. The sign s=0
    and m=n=1 specialize the same change of variables used off zero. -/
theorem zeroTerm_decay {q k : ℕ} [NeZero q] {c : Cutoff} {f : ArithmeticFunction ℝ}
    (hc : ContDiff ℝ ∞ c.g) (w : Smooth4 (bump c k f) D)
    (z : Sample q) (prim : (ch z).IsPrimitive) :
    ‖zeroTerm hc k f z‖ ≤ 2^k*(2097152*D)/(1+|(z.2:ℝ)|)^2 := by
  have dp := w.d₀.pos
  by_cases hq : q = 1
  · have m := twisted_base (q:=q) hc k f z.2 0 (n:=1) le_rfl
    simp only [twisted,linFreq,Int.cast_zero,Nat.cast_one,zero_mul,zero_div,log_one,
      e_zero,mul_one] at m
    have t := mode_bound (F:=scaled q c hc k f z.2) prim 0
    rw [Int.cast_zero,m,norm_mul,scaleConst,norm_mul,norm_e,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),show (q:ℝ)=1 by exact_mod_cast hq,
      div_one,sqrt_one,one_mul] at t
    exact t.trans ((mul_le_mul_of_nonneg_left (w.lower.zero_decay z.2) (by positivity)).trans_eq
      (by ring))
  · rw [zeroTerm,zero_mode prim hq,norm_zero]
    positivity

end

section
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
open scoped ArithmeticFunction.zeta

/-! ### WeightBudget -/

variable {ι : Type*} {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {s : Finset ι}
  {v : ι → ℝ} {k : ι → ℕ} {f : ι → ArithmeticFunction ℝ} {c : Cutoff}
  {X h A : ℝ}

def WeightBudget (c : Cutoff) (X A : ℝ) : Prop :=
  ∀ k : ℕ, ∀ f : ArithmeticFunction ℝ, (f = (ζ : ArithmeticFunction ℝ) ∨
    f = ArithmeticFunction.log) → (2:ℝ)^k ≤ X^2 →
    ∃ R : ℝ, (10982400*(8*R))^4 ≤ A ∧ Nonempty (Smooth4 (bump c k f) R)

theorem eventuallyWeightBudget (hc : ContDiff ℝ ∞ c.g) {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, WeightBudget c X (X^δ) := by
  obtain ⟨D,p,b⟩ := uniformWeights hc
  have d : 0 < D := by linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (isLittleO_log_rpow_atTop (by linarith : 0 < δ/4)).bound
      (show (0:ℝ) < 1/(263577600*D) by positivity)] with X xp l t
  have x : 0 < X := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos (log_pos xp),abs_of_pos (rpow_pos_of_pos x _)] at t
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)] at t
  intro k f kind size
  obtain ⟨R,up,⟨w⟩⟩ := b k f kind
  refine ⟨R,?_,⟨w⟩⟩
  have h := log_le_log (by positivity) size
  rw [log_pow X,Nat.cast_ofNat] at h
  have r := w.d₀.pos
  calc
    _ ≤ (X^(δ/4))^4 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [mul_le_mul_of_nonneg_left (show 1+log (2^k:ℝ) ≤ 3*log X by linarith) d.le]
    _ = _ := by rw [← rpow_mul_natCast x.le]; norm_num

lemma WeightBudget.regular {hc : ContDiff ℝ ∞ c.g}
    (b : WeightBudget c X A) (a : Allowance X A) (r : PrimeLayer s v k f c W J X A h)
    (prim : ∀ z ∈ W, (ch z).IsPrimitive)
    (keep : q = 1 → ∀ i ∈ s,
      (f i = (ζ : ArithmeticFunction ℝ) ∨ f i = ArithmeticFunction.log) →
      ∀ z ∈ W, 2*‖zeroTerm hc (k i) (f i) z‖ ≤ ‖(packets c f k i).eval z‖) :
    RegularLayer s k f hc W J X A := by
  refine ⟨prim,keep,?_⟩
  intro i hi kind _
  have size := ((r.input a).factors.size a r.prod).2.2 i hi
  obtain ⟨R,loss,⟨w⟩⟩ := b (k i) (f i) kind size
  have rp := w.d₀.pos
  exact ⟨_,by positivity,loss, fun z _ sign hs => oscillation_of_smooth4 hc w z.2 sign hs⟩

end

section
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
open scoped ArithmeticFunction.zeta
variable {q J : ℕ} [NeZero q] {c : Cutoff} {X A : ℝ}

/-! ### SingleFourth -/

lemma cost_bound {R : ℝ} (l : (10982400*(8*R))^4 ≤ A)
    (ap : 1 ≤ A) : 2097152*R ≤ A^10 := by
  have p : 2097152*R ≤ A := by
    by_cases z : 1 ≤ 10982400*(8*R)
    · exact (show 2097152*R ≤ 10982400*(8*R) by linarith).trans
        ((le_self_pow₀ z (by decide : (4:ℕ) ≠ 0)).trans l)
    · linarith
  exact p.trans (le_self_pow₀ ap (by decide : (10:ℕ) ≠ 0))

def logScale (K X : ℝ) := (K*(1+log X))^4

/-- The single-factor argument never needs the pointwise divisor bound.
    Its entire budget can be chosen as a fourth power of a logarithm. -/
theorem cutoffLogBudget (hc : ContDiff ℝ ∞ c.g) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ X : ℝ, 1 < X →
      LogBudget X (logScale K X) ∧ WeightBudget c X (logScale K X) := by
  obtain ⟨D,p,b⟩ := uniformWeights hc
  let K := 2^30 + 175718400*D
  have ku : 2^30 ≤ K := by unfold K; linarith
  have kp : 1 ≤ K := by linarith
  refine ⟨K,kp,?_⟩
  intro X x
  have lp := log_pos x
  have lo : K ≤ K*(1+log X) := by nlinarith
  have hi : K*(1+log X) ≤ logScale K X :=
    le_self_pow₀ (kp.trans lo) (by decide : (4:ℕ) ≠ 0)
  refine ⟨⟨x,ku.trans (lo.trans hi),le_trans ?_ hi⟩,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  intro k f kind size
  obtain ⟨R,up,⟨w⟩⟩ := b k f kind
  refine ⟨R,?_,⟨w⟩⟩
  have h := log_le_log (by positivity) size
  rw [log_pow X,Nat.cast_ofNat] at h
  have r := w.d₀.pos
  unfold logScale K
  apply pow_le_pow_left₀ (by positivity)
  linarith [mul_le_mul_of_nonneg_left (show 1+log (2^k:ℝ) ≤ 2*(1+log X) by linarith)
    (show 0 ≤ D by linarith)]

end

end GoldbachReview
end
