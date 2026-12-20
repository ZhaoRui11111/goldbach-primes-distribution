import G11Characters

/-! # 14　高度截断

控制实际核的截断、非零频与平滑误差。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace GoldbachReview

open Finset
open MeasureTheory

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {g : ℝ → ℂ}

/-! ### OffsetPlancherel -/

lemma integral_wave (g : ℝ → ℂ) (t : ℝ) :
    𝓕 g t = ∫ y : ℝ, e (-(y*t)) * g y := by
  rw [fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,e]
  push_cast
  refine congrArg (fun a : ℂ => Complex.exp a * g y) ?_
  ring

lemma transform_positive (g : ℝ → ℂ) (a t : ℝ) :
    𝓕 (onPositive g) (-a*t) =
      ∫ y : ℝ, g y * e (t*(a*exp (32*y))) := by
  rw [integral_wave,exp_subst]
  · apply integral_congr_ae
    filter_upwards with y
    rw [onPositive_exp,Complex.real_smul,show -(exp (32*y)*(-a*t)) = t*(a*exp (32*y)) by ring]
    push_cast
    have h : (exp (32*y):ℂ) ≠ 0 := by exact_mod_cast (exp_pos (32*y)).ne'
    field_simp
  · intro y hy
    rw [onPositive,ite_eq_right (not_lt.mpr hy),mul_zero]

lemma density_mass (g : ℝ → ℂ) :
    (∫ v : ℝ, ‖onPositive g v‖^2) =
    ∫ y : ℝ, ‖g y‖^2/(32*exp (32*y)) := by
  rw [exp_subst]
  · apply integral_congr_ae
    filter_upwards with y
    rw [onPositive_exp,smul_eq_mul,norm_div,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le]
    norm_num
    have h := exp_pos (32*y)
    field_simp
  · intro y hy
    rw [onPositive,ite_eq_right (not_lt.mpr hy),norm_zero]
    norm_num

theorem offset_parseval (hg : ContDiff ℝ ∞ g) (u : halfPeriod g) {a : ℝ} (ap : 0 < a) :
    (∫ t : ℝ, ‖∫ y : ℝ, g y * e (t*(a*exp (32*y)))‖^2) =
      a⁻¹ * ∫ y : ℝ, ‖g y‖^2/(32*exp (32*y)) := by
  let H := transportMap hg u
  simp_rw [← transform_positive]
  change (∫ t : ℝ, ‖𝓕 H (-a*t)‖^2) = _
  rw [Measure.integral_comp_mul_left (fun t => ‖𝓕 H t‖^2) (-a),smul_eq_mul,
    SchwartzMap.integral_norm_sq_fourier,abs_inv,abs_neg,abs_of_pos ap]
  exact congrArg (a⁻¹ * ·) (density_mass g)

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {X W : ℝ} {w : ℝ → ℂ}

/-! ### KernelSeries -/

def arcKernel (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) (t : ℝ) :=
  boxKernel (oscillatingTest_smooth hw t) X W j

lemma arcKernel_integral (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) (t : ℝ) :
    arcKernel hw X W j t =
      ∫ y : ℝ, logTest w X W y * e (((-j:ℤ):ℝ)*y) * e (t*(W/X*exp (32*y))) := by
  change 𝓕 (logTest (oscillatingTest w t) X W) (j:ℝ) = _
  rw [integral_wave]
  apply integral_congr_ae
  filter_upwards with y
  simp only [logTest,oscillatingTest,Int.cast_neg,neg_mul]
  rw [show W/X*exp (32*y) = W*exp (32*y)/X by ring,mul_comm y (j:ℝ)]
  ring

def packetTest (w : ℝ → ℂ) (X W : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) (y : ℝ) :=
  logTest w X W y * harmonicSum s (fun j => -j) c y

lemma packetTest_smooth (hw : ContDiff ℝ ∞ w) (X W : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) :
    ContDiff ℝ ∞ (packetTest w X W s c) := by
  have p (j : ℤ) : ContDiff ℝ ∞ (fun y : ℝ => e (((-j:ℤ):ℝ)*y)) := by
    have l : ContDiff ℝ ∞ (fun y : ℝ => (↑(((-j:ℤ):ℝ)*y):ℂ)) :=
      contDiff_iff_contDiffAt.mpr fun _ => complex_lift (contDiffAt_const.mul contDiffAt_id)
    exact ((contDiff_const.mul l).mul contDiff_const).cexp
  exact (logTest_smooth hw X W).mul (ContDiff.sum fun j _ => contDiff_const.mul (p j))

lemma packetTest_off (w : ℝ → ℂ) (X W : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) :
    halfPeriod (packetTest w X W s c) := by
  intro y hy
  rw [packetTest,logTest_support w X W hy,zero_mul]

theorem kernel_synthesis (hw : ContDiff ℝ ∞ w) (X W : ℝ) (s : Finset ℤ)
    (c : ℤ → ℂ) (t : ℝ) :
    (∑ j ∈ s, c j * arcKernel hw X W j t) =
    ∫ y : ℝ, packetTest w X W s c y * e (t*(W/X*exp (32*y))) := by
  let G := fun j : ℤ => fun y : ℝ => logTest w X W y * e (((-j:ℤ):ℝ)*y) *
    e (t*(W/X*exp (32*y)))
  have b (j : ℤ) : Integrable (G j) := by
    have h : Continuous (logTest w X W) := (logTest_smooth hw X W).continuous
    have l : Continuous (G j) := by unfold G e; fun_prop
    refine l.integrable_of_hasCompactSupport ?_
    exact ((logTest_compact w X W).mul_right (f':=fun y => e (((-j:ℤ):ℝ)*y))).mul_right
      (f':=fun y => e (t*(W/X*exp (32*y))))
  simp_rw [arcKernel_integral hw,← integral_const_mul]
  rw [← integral_finsetSum s (f:=fun j y => c j * G j y)
    (fun j _ => (b j).const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [packetTest,harmonicSum,mul_sum,sum_mul,G]
  exact sum_congr rfl fun j _ => by ring

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Real

/-! ### ArcFourthProfile -/

variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}

open LixiangAnalyticNumberTheory.SieveMethods

variable {w χ : ℝ → ℂ} {C D : ℝ}

def arcProfile (w χ : ℝ → ℂ) (X W r : ℝ) (j : ℤ) (t : ℝ) :=
  χ t * ∫ y : ℝ, logTest w X W (y - log t/32) * e (((-j:ℤ):ℝ)*y) *
    e (r*(W/X*exp (32*y)))

lemma arc_profile_factor (hw : ContDiff ℝ ∞ w) (X W r : ℝ) (j : ℤ)
    {t : ℝ} (tp : 0 < t) (win : χ t = 1) :
    arcKernel hw X W j (r*t) = arcRemod (arcProfile w χ X W r) j t := by
  rw [arcKernel_integral,← integral_sub_right_eq_self _ (log t/32),
    arcRemod,arcProfile,win,one_mul,← integral_mul_const]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  have exp_eq : exp (32*(y-log t/32)) = exp (32*y)/t := by
    rw [show 32*(y-log t/32) = 32*y - log t by ring,exp_sub,exp_log tp]
  rw [exp_eq,show r*t*(W/X*(exp (32*y)/t)) = r*(W/X*exp (32*y)) by field_simp,
    show (((-j:ℤ):ℝ)*(y-log t/32)) = ((-j:ℤ):ℝ)*y + log t/32*j by push_cast; ring,
    e_add,tone_eq,zero_mul,sub_zero]
  ring

/-- The signed high-frequency segment. All dependence on t in the
    demodulated integrand is through χ(t) and the translated smooth weight. -/
theorem BoxSelection.arc_signed (b : BoxSelection s k a hc X F B δ θ ν σ A C)
    (xp : 1 < X) (fp : 1 ≤ F) (hw : ContDiff ℝ ∞ w)
    (r : ℝ) (win : ∀ t ∈ Set.Icc (1:ℝ) 2, χ t = 1)
    (smooth : ∀ j : ℤ, Smooth3 (arcProfile w χ X (volumeScale s k) r j) (D/√F)) :
    F * arcRestTotal s k a hc X F B σ
      (fun j t => arcKernel hw X (volumeScale s k) j (r*t)) (volume.restrict (Set.Icc 1 2)) ≤
      arcLoss X (arcMellinCost D) * (log X ^ C * X^(-(ν+θ)/2)) := by
  refine b.arc_segment xp fp smooth ?_
  intro j t ht
  exact arc_profile_factor hw _ _ r j (zero_lt_one.trans_le ht.1) (win t ht)

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open LixiangAnalyticNumberTheory.DirichletLFunctions

/-! ### ArcFourthLow -/

variable {f q : ℕ} {W : Finset (Sample f)} {K : ℤ → ℝ → ℂ}
  {c : Sample f → ℂ} {μ : Measure ℝ} {D H : ℝ}

lemma heightWeight_add (a b : ℤ) : heightWeight (a+b) ≤ heightWeight a * heightWeight b := by
  simp only [heightWeight,Int.cast_add,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [abs_add_le (a:ℝ) b, mul_nonneg (abs_nonneg (a:ℝ)) (abs_nonneg (b:ℝ))]

lemma heightWeight_sub (a b : ℤ) : heightWeight (a-b) ≤ heightWeight a * heightWeight b := by
  rw [sub_eq_add_neg]
  exact (heightWeight_add _ _).trans_eq (by simp [heightWeight])

lemma arc_low_pair {t : ℝ} (cap : ∀ j : ℤ, ‖K j t‖ ≤ D/heightWeight j)
    (x : ArcPairIndex f) :
    ‖arcKPair K x t‖ ≤ D^2 / heightWeight (arcPair x).2 := by
  refine (arc_mul_bound (cap x.1.2) (cap x.2.2)).trans ?_
  rw [div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by unfold heightWeight; positivity)
    (heightWeight_add _ _)

lemma arc_low_cross {t : ℝ} (cap : ∀ j : ℤ, ‖K j t‖ ≤ D/heightWeight j)
    (x y : ArcPairIndex f) :
    ‖arcCross K x y t‖ ≤ D^4 / heightWeight (arcDelta x y) := by
  rw [arcCross,norm_mul,Complex.norm_conj]
  have ty := arc_low_pair cap y
  refine (mul_le_mul (arc_low_pair cap x) ty (norm_nonneg _)
    (by unfold heightWeight; positivity)).trans ?_
  rw [div_mul_div_comm,←sq,show D^4 = (D^2)^2 by ring]
  exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg D) 2) (by unfold heightWeight; positivity)
    (heightWeight_sub _ _)

theorem arc_low (W : Finset (Sample f)) (p : ∀ j, ContinuousOn (K j) (Set.Icc (-2) 2))
    (cap : ∀ j : ℤ, ∀ t ∈ Set.Icc (-2:ℝ) 2, ‖K j t‖ ≤ D/heightWeight j) :
    ArcKernel W K (volume.restrict (Set.Icc (-2:ℝ) 2)) (4*D^4) := by
  refine ⟨by positivity,?_,?_⟩
  · intro x _ y _
    have t : ContinuousOn (arcCross K x y) (Set.Icc (-2) 2) :=
      ((p _).mul (p _)).mul ((p _).mul (p _)).star
    exact t.integrableOn_Icc
  · intro x _ y _
    refine (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
      (fun t ht => arc_low_cross (fun j => cap j t ht) x y)).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by norm_num : (-2:ℝ) ≤ 2)]
    ring

theorem BoxSelection.arc_small {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
    {cut : Cutoff} {hc : ContDiff ℝ ∞ cut.g} {X B δ θ ν σ A C : ℝ}
    (b : BoxSelection s k a hc X 1 B δ θ ν σ A C)
    (xp : 1 < X) (p : ∀ j, ContinuousOn (K j) (Set.Icc (-2) 2))
    (cap : ∀ j : ℤ, ∀ t ∈ Set.Icc (-2:ℝ) 2, ‖K j t‖ ≤ D/heightWeight j) :
    arcRestTotal s k a hc X 1 B σ K (volume.restrict (Set.Icc (-2:ℝ) 2)) ≤
      arcLoss X (4*D^4) * (Real.log X ^ C * X^(-(ν+θ)/2)) := by
  apply b.arc_rest xp le_rfl (by positivity)
  intro f inst _ u _
  rw [div_one]
  exact arc_low _ p cap

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open Real
variable {a b da db h v : ℝ → ℂ} {A B L : ℝ}

/-! ### ArcFourthInverse -/

structure ArcTwo (a : ℝ → ℂ) (A : ℝ) where
  d : ℝ → ℂ
  w : Weight a d
  b : ℝ → ℂ
  w₁ : Weight d b
  bounds : ∀ x ∈ compactRange, ‖a x‖ ≤ A ∧ ‖d x‖ ≤ A ∧ ‖b x‖ ≤ A

def ArcTwo.mul (p : ArcTwo a A) (r : ArcTwo b B) : ArcTwo (fun t => a t * b t) (4*A*B) := by
  have t := p.w.arcMul r.w
  have u := (p.w₁.arcMul r.w).arcAdd (p.w.arcMul r.w₁)
  refine ⟨_,t,_,u,?_⟩
  intro x hx
  obtain ⟨a₀,a₁,a₂⟩ := p.bounds x hx
  obtain ⟨b₀,b₁,b₂⟩ := r.bounds x hx
  have m := mul_nonneg ((norm_nonneg _).trans a₀) ((norm_nonneg _).trans b₀)
  exact ⟨(arc_mul_bound a₀ b₀).trans (by linarith only [m]),
    (arc_add_bound (arc_mul_bound a₁ b₀) (arc_mul_bound a₀ b₁)).trans (by linarith only [m]),
    (arc_add_bound (arc_add_bound (arc_mul_bound a₂ b₀) (arc_mul_bound a₁ b₁))
      (arc_add_bound (arc_mul_bound a₁ b₁) (arc_mul_bound a₀ b₂))).trans_eq (by ring)⟩

/-- |h| ≥ L and upper bounds on h' and h'' imply C² control of 1/h. -/
def arc_inverse (p : Weight a da) (r : Weight da b)
    (lp : 0 < L) (low : ∀ x ∈ compactRange, L ≤ ‖a x‖)
    (high : ∀ x ∈ compactRange, ‖da x‖ ≤ 8192*L ∧ ‖b x‖ ≤ 8192*L) :
    ArcTwo a⁻¹ (2^30/L) := by
  let d := fun x => (-da x) * (a⁻¹ x * a⁻¹ x)
  have nz (x) (hx : x ∈ compactRange) : a x ≠ 0 :=
    norm_pos_iff.mp (lp.trans_le (low x hx))
  have w : Weight a⁻¹ d := by
    constructor
    · intro x hx
      simpa only [d,Pi.inv_apply,div_eq_mul_inv,sq,mul_inv] using (p.slope x hx).inv (nz x hx)
    · have t : ContinuousOn a⁻¹ compactRange := p.continuous.inv₀ nz
      exact p.cont.neg.mul (t.mul t)
  have neg : Weight (-da) (-b) := ⟨fun x hx => (r.slope x hx).neg,r.cont.neg⟩
  have w₁ := neg.arcMul (w.arcMul w)
  refine ⟨d,w,_,w₁,?_⟩
  intro x hx
  obtain ⟨m,n⟩ := high x hx
  have inv : ‖a⁻¹ x‖ ≤ 1/L := by
    rw [Pi.inv_apply,norm_inv,← one_div]
    exact one_div_le_one_div_of_le lp (low x hx)
  have md : ‖-da x‖ ≤ 8192*L := (norm_neg _).trans_le m
  have nb : ‖-b x‖ ≤ 8192*L := (norm_neg _).trans_le n
  have z := arc_mul_bound inv inv
  have d₁ : ‖d x‖ ≤ 8192/L :=
    (arc_mul_bound md z).trans_eq (by field_simp)
  refine ⟨inv.trans (div_le_div_of_nonneg_right (by norm_num) lp.le),
    d₁.trans (div_le_div_of_nonneg_right (by norm_num) lp.le),?_⟩
  have k := (norm_add_le ..).trans
    (add_le_add (arc_mul_bound nb z)
      (arc_mul_bound md ((norm_add_le ..).trans
        (add_le_add (arc_mul_bound d₁ inv) (arc_mul_bound inv d₁)))))
  refine k.trans ?_
  field_simp
  norm_num

/-! ### ArcFourthIBP -/

def arcOsc (a v : ℝ → ℂ) := ∫ t in (1/2:ℝ)..4, a t * v t

lemma arc_ibp (p : Weight a da) (z : Vanish a)
    (w : Weight v (fun x => v x * h x)) :
    arcOsc da v = -arcOsc (fun x => a x * h x) v := by
  have t := intervalIntegral.integral_deriv_mul_eq_sub (u:=a) (u':=da) (v:=v)
    (v':=fun x => v x * h x) (a:=(1/2:ℝ)) (b:=4)
    (by rw [compact_eq]; exact p.slope) (by rw [compact_eq]; exact w.slope)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) p.cont)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) w.cont)
  rw [z.left,z.right,zero_mul,zero_mul,sub_zero] at t
  rw [eq_neg_iff_add_eq_zero,arcOsc,arcOsc,← intervalIntegral.integral_add]
  · refine Eq.trans ?_ t
    exact intervalIntegral.integral_congr fun x _ => by ring
  · exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (p.cont.mul w.continuous)
  · simp_rw [mul_right_comm (a _) _ (v _),mul_assoc]
    exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (p.continuous.mul w.cont)

lemma arc_transfer (p : Weight a da) (z : Vanish a)
    (w : Weight v (fun x => v x * h x)) (inv : Weight h⁻¹ db)
    (nz : ∀ x ∈ compactRange, h x ≠ 0) :
    arcOsc a v = -arcOsc (fun x => da x * h⁻¹ x + a x * db x) v := by
  have vz : Vanish (fun x => a x * h⁻¹ x) :=
    ⟨by simp only [z.left,zero_mul],by simp only [z.right,zero_mul]⟩
  rw [arc_ibp (p.arcMul inv) vz w,neg_neg]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [compact_eq] at hx
  simp only [Pi.inv_apply,mul_assoc,inv_mul_cancel_left₀ (nz _ hx)]

lemma arc_plain (pa : 0 ≤ A) (p : ∀ x ∈ compactRange, ‖a x‖ ≤ A) (u : ∀ x, ‖v x‖ = 1) :
    ‖arcOsc a v‖ ≤ 4*A := by
  have r := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/2:ℝ)) (b:=4)
    (f:=fun x => a x * v x) (C:=A) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at hx
      rw [norm_mul,u,mul_one]
      exact p x ⟨hx.1.le,hx.2⟩)
  exact r.trans (by norm_num; linarith)

theorem arc_twice (p : ArcTwo a A) (z : Vanish a) (z₁ : Vanish p.d)
    (w : Weight v (fun x => v x * h x)) (unit : ∀ x, ‖v x‖ = 1)
    (inv : ArcTwo h⁻¹ B) (nz : ∀ x ∈ compactRange, h x ≠ 0) :
    ‖arcOsc a v‖ ≤ 32*A*B^2 := by
  let r := p.mul inv
  have v₁ : Vanish r.d := by
    change Vanish (fun x => p.d x * h⁻¹ x + a x * inv.d x)
    exact ⟨by simp only [z.left,z₁.left,zero_mul,zero_add],
      by simp only [z.right,z₁.right,zero_mul,zero_add]⟩
  have e : arcOsc a v = -arcOsc r.d v := arc_transfer p.w z w inv.w nz
  rw [e,arc_transfer r.w₁ v₁ w inv.w nz,neg_neg]
  have aa := (norm_nonneg _).trans (p.bounds 4 (by constructor <;> norm_num)).1
  have bb := (norm_nonneg _).trans (inv.bounds 4 (by constructor <;> norm_num)).1
  refine (arc_plain (A:=2*(4*A*B*B)) (by positivity) ?_ unit).trans_eq (by ring)
  intro x hx
  exact arc_add_bound (arc_mul_bound (r.bounds x hx).2.2 (inv.bounds x hx).1)
    (arc_mul_bound (r.bounds x hx).2.1 (inv.bounds x hx).2.1)

/-! ### ArcFourthPhase -/

def arcShape (r x : ℝ) := r * exp (32*(x-2))
def arcPhase (j : ℤ) (r x : ℝ) := -(j:ℝ)*(x-2) + arcShape r x
def arcGradient (j : ℤ) (r x : ℝ) := freq (-(j:ℝ) + 32*arcShape r x)
def arcAccel (r x : ℝ) := freq (32*(32*arcShape r x))
def arcJerk (r x : ℝ) := freq (32*(32*(32*arcShape r x)))

lemma arcShape_deriv (r x : ℝ) : HasDerivAt (arcShape r) (32*arcShape r x) x := by
  have p := (((hasDerivAt_id' x).sub_const 2).const_mul 32).exp.const_mul r
  unfold arcShape
  convert p using 1
  ring

lemma arcPhase_deriv (j : ℤ) (r x : ℝ) :
    HasDerivAt (arcPhase j r) (-(j:ℝ) + 32*arcShape r x) x := by
  have t := (((hasDerivAt_id' x).sub_const 2).const_mul (-(j:ℝ))).add (arcShape_deriv r x)
  rw [mul_one] at t
  exact t

lemma arc_freq_deriv {g : ℝ → ℝ} {x y : ℝ} (t : HasDerivAt g y x) :
    HasDerivAt (fun t => freq (g t)) (freq y) x :=
  (t.const_mul (2*π)).ofReal_comp.mul_const Complex.I

lemma arc_gradient (j : ℤ) (r : ℝ) : Weight (arcGradient j r) (arcAccel r) := by
  refine ⟨fun x _ => arc_freq_deriv (((arcShape_deriv r x).const_mul 32).const_add (-(j:ℝ))),?_⟩
  unfold arcAccel freq arcShape
  fun_prop

lemma arc_accel (r : ℝ) : Weight (arcAccel r) (arcJerk r) := by
  refine ⟨fun x _ => arc_freq_deriv (((arcShape_deriv r x).const_mul 32).const_mul 32),?_⟩
  unfold arcJerk freq arcShape
  fun_prop

lemma arc_tone (j : ℤ) (r : ℝ) :
    Weight (fun x => e (arcPhase j r x)) (fun x => e (arcPhase j r x) * arcGradient j r x) := by
  constructor
  · intro x _
    have t := (((arcPhase_deriv j r x).const_mul (2*π)).ofReal_comp.mul_const Complex.I).cexp
    simp only [arcGradient,e,freq,Complex.ofReal_mul,Complex.ofReal_ofNat] at t ⊢
    exact t
  · unfold e arcPhase arcGradient freq arcShape
    fun_prop

lemma arc_freq_upper (y : ℝ) : ‖freq y‖ ≤ 8*|y| := by
  rw [freq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _)

lemma arc_gradient_bounds {j : ℤ} {r x : ℝ} (hx : x ∈ compactRange)
    (l : 64*|r| * exp 64 ≤ |(j:ℝ)|) :
    |(j:ℝ)|/2 ≤ ‖arcGradient j r x‖ ∧
    ‖arcAccel r x‖ ≤ 8192*(|(j:ℝ)|/2) ∧ ‖arcJerk r x‖ ≤ 8192*(|(j:ℝ)|/2) := by
  have p : |32*arcShape r x| ≤ |(j:ℝ)|/2 := by
    rw [arcShape,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (by norm_num : (0:ℝ)<32)]
    have m : exp (32*(x-2)) ≤ exp 64 := exp_le_exp.mpr (by linarith [hx.2])
    nlinarith [mul_le_mul_of_nonneg_left m (abs_nonneg r)]
  refine ⟨le_trans ?_ (freq_norm _),le_trans (arc_freq_upper _) ?_,le_trans (arc_freq_upper _) ?_⟩
  · have e := abs_sub (-(j:ℝ)+32*arcShape r x) (32*arcShape r x)
    rw [add_sub_cancel_right,abs_neg] at e
    linarith
  · rw [abs_mul 32,abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith [abs_nonneg (j:ℝ)]
  · rw [abs_mul 32,abs_mul 32,abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open Real
variable {a b da db h v : ℝ → ℂ} {A B L : ℝ}

variable {w : ℝ → ℂ} {X W D t : ℝ} {j : ℤ}

/-! ### ArcFourthTail -/

def arcShift (w : ℝ → ℂ) (X W y : ℝ) := logTest w X W (y-2)

lemma arcShift_zero (w : ℝ → ℂ) (X W : ℝ) : Vanish (arcShift w X W) :=
  ⟨logTest_support _ _ _ (by norm_num),logTest_support _ _ _ (by norm_num)⟩

lemma arcShift_deriv_zero (p : ArcTwo (arcShift w X W) D) :
    Vanish p.d := by
  have top (x : ℝ) (hx : x ∈ compactRange) (u : 1/2 < |x-2|) : p.d x = 0 := by
    have h : arcShift w X W =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isOpen_lt (continuous_const (y:=(1/2:ℝ)))
        (show Continuous (fun y : ℝ => |y-2|) by fun_prop)).mem_nhds u] with y hy
      exact logTest_support _ _ _ (le_of_lt hy)
    exact (p.w.slope x hx).unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq h)
  constructor
  · exact top _ (by constructor <;> norm_num) (by norm_num)
  · exact top _ (by constructor <;> norm_num) (by norm_num)

lemma arcKernel_osc (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) (t : ℝ) :
    arcKernel hw X W j t =
      arcOsc (arcShift w X W) (fun x => e (arcPhase j (t*(W/X)) x)) := by
  rw [arcKernel_integral,← integral_sub_right_eq_self _ (2:ℝ),arcOsc,
      intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 4),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [arcShift,arcPhase,arcShape,e_add,Int.cast_neg,mul_assoc]
  · intro x hx
    rw [arcShift,logTest_support,zero_mul]
    rw [Set.mem_Ioc] at hx
    by_contra! h
    have z := _root_.abs_lt.mp h
    exact hx ⟨by linarith,by linarith⟩

/-- Quadratic nonstationary decay for every offset t in the high frequency range.
    The C² bound D is imposed only on the translated, non-oscillatory weight. -/
theorem arcKernel_high (hw : ContDiff ℝ ∞ w) (p : ArcTwo (arcShift w X W) D)
    (jp : 1 ≤ |(j:ℝ)|) (high : 64*|t*(W/X)| * exp 64 ≤ |(j:ℝ)|) :
    ‖arcKernel hw X W j t‖ ≤ 2^67*D / (j:ℝ)^2 := by
  have l : 0 < |(j:ℝ)|/2 := by linarith
  have low := fun x (hx : x ∈ compactRange) => (arc_gradient_bounds hx high).1
  let inv := arc_inverse (arc_gradient j (t*(W/X))) (arc_accel _)
    l low (fun _ hx => (arc_gradient_bounds hx high).2)
  have nz x hx := norm_pos_iff.mp (l.trans_le (low x hx))
  rw [arcKernel_osc]
  refine (arc_twice p (arcShift_zero _ _ _) (arcShift_deriv_zero p) (arc_tone j _)
    (fun _ => norm_e _) inv nz).trans_eq ?_
  rw [div_pow,div_pow,sq_abs]
  ring

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X F B η ξ : ℝ} {w : ℝ → ℂ}

/-! ### GaussTruncation -/

abbrev BoxFunc := (r : ℕ) → Indices (slots r) → ℂ

def arcFold (X η : ℝ) (g : BoxFunc) :=
  let D := fun r => ∑ u ∈ activeSet (slots r) (depth X) X η, g r u
  5*D 0 - 10*D 1 + 10*D 2 - 5*D 3 + D 4

lemma arcFold_add (X η : ℝ) (g h : BoxFunc) :
    arcFold X η (fun r u => g r u + h r u) = arcFold X η g + arcFold X η h := by
  simp only [arcFold,sum_add_distrib]
  ring

lemma arcFold_congr {g h : BoxFunc} (m : ∀ r, r < 5 →
    ∀ u ∈ activeSet (slots r) (depth X) X η, g r u = h r u) :
    arcFold X η g = arcFold X η h := by
  have e (r : ℕ) (hr : r < 5) :
      (∑ u ∈ activeSet (slots r) (depth X) X η, g r u) =
        ∑ u ∈ activeSet (slots r) (depth X) X η, h r u :=
    sum_congr rfl (m r hr)
  simp only [arcFold,e 0 (by decide),e 1 (by decide),e 2 (by decide),
    e 3 (by decide),e 4 (by decide)]

def arcBoxAt (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w)
    (X ξ : ℝ) (W : Finset SourcePoint) (r : ℕ) (u : Indices (slots r)) :=
  arcWindow q a W
    (sourceCoeff (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff X)
    (arcKernel hw X (volumeScale (slots r) (extendIndex u))) ξ

theorem arcWindow_column (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    (hw : ContDiff ℝ ∞ w) (a : ℕ) (η ξ B : ℝ) (r : ℕ) :
    (∑ j ∈ Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ),
      ∑ s ∈ arcSources q, arcFactor q a s *
        kernelColumn s.2 (oscillatingTest_smooth hw ξ) X η standardCutoff r j) =
    ∑ u ∈ activeSet (slots r) (depth X) X η,
      arcBoxAt q a hw X ξ (fullWindow X F B) r u := by
  simp only [arcBoxAt,arcWindow_eq fp big,kernelColumn,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  rfl

def arcPartial (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w) (X η ξ F B : ℝ) :=
  ∑ j ∈ Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ), arcMode q a hw X η ξ j

/-- Finite form of (7) on the actual frequency window. -/
theorem arcPartial_eq (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    (hw : ContDiff ℝ ∞ w) (a : ℕ) (η ξ B : ℝ) :
    arcPartial q a hw X η ξ F B =
      arcFold X η (arcBoxAt q a hw X ξ (fullWindow X F B)) := by
  have l := arcWindow_column fp big hw a η ξ B
  simp only [arcFold,← l]
  simp only [arcPartial,arcMode,combinedMode,mul_add,mul_sub,
    sum_add_distrib,sum_sub_distrib]
  simp only [mul_left_comm (arcFactor q a _) (5:ℂ),mul_left_comm (arcFactor q a _) (10:ℂ),
    ← mul_sum]

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X η : ℝ}

/-! ### GaussFoldBound -/

def foldCost (X : ℝ) := 1024*(8*(1+log X))^10

lemma foldCost_nonneg (X : ℝ) : 0 ≤ foldCost X := by unfold foldCost; positivity

lemma five_norm_sq (a b c d f : ℂ) (M : ℝ) (u : 0 ≤ M)
    (ha : ‖a‖^2 ≤ M) (hb : ‖b‖^2 ≤ M) (hc : ‖c‖^2 ≤ M)
    (hd : ‖d‖^2 ≤ M) (hf : ‖f‖^2 ≤ M) :
    ‖5*a - 10*b + 10*c - 5*d + f‖^2 ≤ 1024*M := by
  have h : ‖5*a - 10*b + 10*c - 5*d + f‖ ≤ 32*√M := by
    refine (norm_add_le ..).trans ?_
    refine (add_le_add (norm_sub_le ..) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (norm_sub_le ..) le_rfl) le_rfl) le_rfl).trans ?_
    simp only [norm_mul]
    norm_num
    linarith [le_sqrt_of_sq_le ha,le_sqrt_of_sq_le hb,le_sqrt_of_sq_le hc,
      le_sqrt_of_sq_le hd,le_sqrt_of_sq_le hf,sqrt_nonneg M]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by rw [mul_pow,sq_sqrt u]; ring)

lemma fold_column_sq (xp : 1 < X) (η : ℝ) (g : BoxFunc) (r : ℕ) (hr : r < 5) :
    ‖∑ u ∈ activeSet (slots r) (depth X) X η, g r u‖^2 ≤
      (8*(1+log X))^10 *
        ∑ k ∈ range 5, ∑ u ∈ activeSet (slots k) (depth X) X η, ‖g k u‖^2 := by
  let S := activeSet (slots r) (depth X) X η
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun u => ‖g r u‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (g r)) 2).trans (h.trans ?_)
  refine mul_le_mul (active_count_log (slots_small hr) xp η) ?_ (by positivity) (by positivity)
  exact single_le_sum (f:=fun k => ∑ u ∈ activeSet (slots k) (depth X) X η, ‖g k u‖^2)
    (fun _ _ => by positivity) (mem_range.mpr hr)

theorem arcFold_sq (xp : 1 < X) (η : ℝ) (g : BoxFunc) :
    ‖arcFold X η g‖^2 ≤ foldCost X *
      ∑ r ∈ range 5, ∑ u ∈ activeSet (slots r) (depth X) X η, ‖g r u‖^2 := by
  have h := fold_column_sq xp η g
  rw [foldCost,mul_assoc]
  exact five_norm_sq _ _ _ _ _ _ (by positivity) (h 0 (by decide))
    (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide))

theorem arcFold_measurable (g : ℝ → BoxFunc)
    (meas : ∀ r, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X η,
      Measurable (fun x => g x r u)) :
    Measurable (fun x => arcFold X η (g x)) := by
  have h (r : ℕ) (hr : r < 5) :
      Measurable (fun x => ∑ u ∈ activeSet (slots r) (depth X) X η, g x r u) :=
    measurable_fun_sum _ (meas r hr)
  have t₀ := h 0 (by decide)
  have t₁ := h 1 (by decide)
  have t₂ := h 2 (by decide)
  have t₃ := h 3 (by decide)
  have t₄ := h 4 (by decide)
  unfold arcFold
  exact ((((t₀.const_mul 5).sub (t₁.const_mul 10)).add
    (t₂.const_mul 10)).sub (t₃.const_mul 5)).add t₄

/-! ### GaussFoldIntegral -/

lemma gauss_integral_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (D : ℝ)
    (m : ∀ i ∈ s, IntegrableOn (g i) (Set.Ioc 0 1) ∧
      X * (∫ x in Set.Ioc (0:ℝ) 1, g i x) ≤ D) :
    IntegrableOn (fun x => ∑ i ∈ s, g i x) (Set.Ioc 0 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, ∑ i ∈ s, g i x) ≤ s.card * D := by
  refine ⟨integrable_finsetSum _ (fun i h => (m i h).1),?_⟩
  rw [integral_finsetSum _ (fun i h => (m i h).1),mul_sum]
  exact (sum_le_sum (fun i h => (m i h).2)).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem arcFold_integral (xp : 1 < X) (η : ℝ) (g : ℝ → BoxFunc) (D : ℝ)
    (dp : 0 ≤ D) (meas : ∀ r, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X η,
      Measurable (fun x => g x r u))
    (bounds : ∀ r, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X η,
      IntegrableOn (fun x => ‖g x r u‖^2) (Set.Ioc 0 1) ∧
      X * (∫ x in Set.Ioc (0:ℝ) 1, ‖g x r u‖^2) ≤ D) :
    IntegrableOn (fun x => ‖arcFold X η (g x)‖^2) (Set.Ioc 0 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, ‖arcFold X η (g x)‖^2) ≤ foldCost X ^ 2 * D := by
  let H := fun r x => ∑ u ∈ activeSet (slots r) (depth X) X η, ‖g x r u‖^2
  let L := (8*(1+log X))^10
  have lp : 0 ≤ L := by unfold L; positivity
  have column (r : ℕ) (hr : r ∈ range 5) :
      IntegrableOn (H r) (Set.Ioc 0 1) ∧ X * (∫ x in Set.Ioc (0:ℝ) 1, H r x) ≤ L*D := by
    have b := mem_range.mp hr
    have v := gauss_integral_sum (activeSet (slots r) (depth X) X η)
      (fun u x => ‖g x r u‖^2) D (bounds r b)
    exact ⟨v.1,v.2.trans (mul_le_mul_of_nonneg_right (active_count_log (slots_small b) xp η) dp)⟩
  obtain ⟨ih,bh⟩ := gauss_integral_sum (range 5) H (L*D) column
  have a : IntegrableOn (fun x => foldCost X * ∑ r ∈ range 5, H r x) (Set.Ioc 0 1) :=
    ih.const_mul _
  have q := a.mono'
    (((arcFold_measurable g meas).norm.pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact arcFold_sq xp η (g x))
  refine ⟨q,?_⟩
  have p : 0 < X := by linarith
  refine (mul_le_mul_of_nonneg_left
    (integral_mono q a (fun x => arcFold_sq xp η (g x))) p.le).trans ?_
  rw [integral_const_mul,mul_left_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (foldCost_nonneg X)
  refine bh.trans ?_
  rw [card_range,Nat.cast_ofNat,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (5:ℝ) ≤ 1024) lp) dp

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter

/-! ### GaussWindowSplit -/

variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X F B η θ ξ ν δ σ A : ℝ} {w : ℝ → ℂ}
  {S : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}

lemma arcFactor_val (q a : ℕ) [NeZero q] (s : Source) :
    arcFactor q (a:ZMod q).val s = arcFactor q a s := by
  rw [arcFactor,arcFactor,ZMod.natCast_zmod_val]

def arcRest (q a : ℕ) [NeZero q] (S : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g) (X F B σ : ℝ)
    (K : ℤ → ℝ → ℂ) (ξ : ℝ) :=
  ∑ i ∈ range (maxSource X F) with i+1 ∣ q,
    ∑ u ∈ leftKeys S k X (((i+1:ℕ):ℝ)*F) σ,
      arcResponse q (sampleLayer (i+1) (windowHeight X F B) S k f hc X u)
        (boxCoeff S k f c X) K (a:ZMod q) ξ

def arcDiscard (S : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) (X F B : ℝ) :=
  (fullWindow X F B).filter fun z => ‖sourceCoeff S k f c X z‖ < 1/X^2

set_option maxRecDepth 4000 in
theorem AllSources.arc_split (r : AllSources S k f hc X F B δ θ ν σ A)
    (x : 1 < X) (fp : 1 ≤ F) (q a : ℕ) [NeZero q] (K : ℤ → ℝ → ℂ) (ξ : ℝ) :
    arcWindow q a (fullWindow X F B) (sourceCoeff S k f c X) K ξ =
      arcWindow q a (arcDiscard S k f c X F B) (sourceCoeff S k f c X) K ξ +
      (arcWindow q a (picked S k f hc X F B σ) (sourceCoeff S k f c X) K ξ +
        arcRest q a S k f hc X F B σ K ξ) := by
  let g := fun z : SourcePoint =>
    if z.1.1 ∣ q then arcFactor q a z.1 * sourceCoeff S k f c X z * K z.2 ξ else 0
  have h (W : Finset SourcePoint) :
      arcWindow q a W (sourceCoeff S k f c X) K ξ = ∑ z ∈ W, g z := by
    rw [arcWindow,sum_filter]
  rw [h,h,h,r.split x fp g]
  congr 2
  rw [arcRest,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun u _ => ?_
  rw [arcResponse,ite_sum_zero]
  refine sum_congr rfl fun z _ => ?_
  rw [arcFactor_val]
  rfl

def arcSmallAt (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w)
    (X ξ F B : ℝ) (r : ℕ) (u : Indices (slots r)) :=
  arcBoxAt q a hw X ξ (arcDiscard (slots r) (extendIndex u)
    (ingredients (muCut X) r) standardCutoff X F B) r u

def arcPickedAt (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w)
    (X ξ F B σ : ℝ) (r : ℕ) (u : Indices (slots r)) :=
  arcBoxAt q a hw X ξ (picked (slots r) (extendIndex u)
    (ingredients (muCut X) r) standardCutoff_smooth X F B σ) r u

def arcLeftAt (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w)
    (X ξ F B σ : ℝ) (r : ℕ) (u : Indices (slots r)) :=
  arcRest q a (slots r) (extendIndex u) (ingredients (muCut X) r)
    standardCutoff_smooth X F B σ (arcKernel hw X (volumeScale (slots r) (extendIndex u))) ξ

theorem SelectedBoxes.arc_split {C : ℝ} (b : SelectedBoxes B X δ θ ν σ A C)
    (x : 1 < X) (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    (hw : ContDiff ℝ ∞ w) (a : ℕ) (η ξ : ℝ) :
    arcPartial q a hw X η ξ F B =
      arcFold X η (arcSmallAt q a hw X ξ F B) +
        (arcFold X η (arcPickedAt q a hw X ξ F B σ) +
          arcFold X η (arcLeftAt q a hw X ξ F B σ)) := by
  have t : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n:=q)
  have fm := (le_mul_of_one_le_left (zero_le_one.trans fp) t).trans big
  rw [arcPartial_eq fp big,← arcFold_add,← arcFold_add]
  apply arcFold_congr
  intro r hr u hu
  exact AllSources.arc_split (b fp fm η hr u hu).sources x fp q a
    (arcKernel hw X (volumeScale (slots r) (extendIndex u))) ξ

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X F B η θ ξ ν δ σ A C x : ℝ} {w : ℝ → ℂ}

/-! ### GaussDecomposition -/

def arcHigh (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w) (X η ξ F B : ℝ) :=
  ∑' j : {j : ℤ // j ∉ Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ)},
    arcMode q a hw X η ξ j.val

theorem arcModel_cut (xp : 0 < X) (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (q a : ℕ) [NeZero q] (ξ F B : ℝ) :
    arcModel q a w X ξ = arcPartial q a hw X η ξ F B + arcHigh q a hw X η ξ F B := by
  have h := arcMode_sum xp hw v q a ξ
  exact h.tsum_eq.symm.trans (h.summable.sum_add_tsum_subtype_compl
    (Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ))).symm

def arcTiny (q a : ℕ) [NeZero q] (X η ξ F B : ℝ) :=
  arcFold X η (arcSmallAt q a (primeCutoff_smooth η) X ξ F B)

def arcChosenSum (q a : ℕ) [NeZero q] (X η ξ F B σ : ℝ) :=
  arcFold X η (arcPickedAt q a (primeCutoff_smooth η) X ξ F B σ)

def arcOtherSum (q a : ℕ) [NeZero q] (X η ξ F B σ : ℝ) :=
  arcFold X η (arcLeftAt q a (primeCutoff_smooth η) X ξ F B σ)

theorem SelectedBoxes.gauss_model (b : SelectedBoxes B X δ θ ν σ A C)
    (xp : 1 < X) (hp : 0 < η) (hu : η ≤ 1) (fp : 1 ≤ F)
    (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) (a : ℕ) (ξ : ℝ) :
    arcModel q a (primeCutoff η) X ξ =
      arcTiny q a X η ξ F B + (arcChosenSum q a X η ξ F B σ + arcOtherSum q a X η ξ F B σ)
      + arcHigh q a (primeCutoff_smooth η) X η ξ F B := by
  rw [arcModel_cut (by linarith : 0 < X) (primeCutoff_smooth η)
    (primeCutoff_window hp hu) q a ξ F B,b.arc_split xp fp big]
  rfl

lemma gauss_split_norm {p s m l u v r : ℂ} {D : ℝ} (e : m = l + (u+v) + r)
    (d : ‖s-m‖ ≤ D) :
    ‖p‖ ≤ (‖p-s‖+D+‖r‖+‖l‖) + (‖u‖+‖v‖) := by
  calc
    _ = ‖(((p-s)+(s-m))+r+l) + (u+v)‖ := by rw [e]; congr 1; ring
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_add_le _ _))
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      exact (norm_add_le _ _).trans (add_le_add_right d _)

def arcBudget (q a : ℕ) [NeZero q] (X η x ξ F B : ℝ) :=
  ‖primeWave X x - smoothMangoldt (primeCutoff η) X x‖ +
    8*(1+log X)^2 * X^(-3/4:ℝ) +
    ‖arcHigh q a (primeCutoff_smooth η) X η ξ F B‖ + ‖arcTiny q a X η ξ F B‖

/-- Pointwise reduction to the actual selected and remaining sums.
    The budget lists the four terms that require integral estimates. -/
theorem SelectedBoxes.gauss_point (b : SelectedBoxes B X δ θ ν σ A C)
    (xp : 1 < X) (hp : 0 < η) (hu : η ≤ 1) (fp : 1 ≤ F)
    (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) (ha : a.Coprime q) (x : ℝ) :
    let ξ := X*(x-(a:ℝ)/q)
    ‖primeWave X x‖ ≤ arcBudget q a X η x ξ F B +
      (‖arcChosenSum q a X η ξ F B σ‖ + ‖arcOtherSum q a X η ξ F B σ‖) := by
  have hq : (q:ℝ) ≤ √X := by
    rw [sqrt_eq_rpow]
    exact (le_mul_of_one_le_right (by positivity) fp).trans big
  have t := SelectedBoxes.gauss_model b xp hp hu fp big a (X*(x-(a:ℝ)/q))
  exact gauss_split_norm t (prime_arc_point xp.le hp hu x ha hq).2

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X G : ℝ}

/-! ### GaussBudget -/

def primeWidth (X G : ℝ) := log X ^ (-(2*G+40))

lemma primeWidth_bounds (g : 0 ≤ G) :
    ∀ᶠ X : ℝ in atTop, 0 < primeWidth X G ∧ primeWidth X G ≤ 1 ∧ 1/X ≤ primeWidth X G := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop (2*G+40) (by norm_num : (0:ℝ)<1)).bound zero_lt_one]
    with X xp l b
  have p : 0 < X := by linarith
  have t : 1 ≤ log X^(2*G+40) := one_le_rpow l (by linarith)
  rw [Real.norm_eq_abs,abs_of_pos (by linarith : 0 < log X^(2*G+40)),rpow_one,one_mul,
    Real.norm_eq_abs,abs_of_pos p] at b
  rw [primeWidth,rpow_neg (log_pos xp).le]
  exact ⟨by positivity,inv_le_one_of_one_le₀ t,one_div_le_one_div_of_le
    (by linarith) b |>.trans_eq (one_div _ )⟩

theorem smoothing_log_error (g : 0 ≤ G) :
    ∀ᶠ X : ℝ in atTop,
      X * (∫ x in (0:ℝ)..1,
        ‖primeWave X x - smoothMangoldt (primeCutoff (primeWidth X G)) X x‖^2)
      ≤ log X ^ (-G-10) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 16),
    primeWidth_bounds g] with X xp l w
  have p : 0 < X := by linarith
  have lg := log_pos xp
  have u : log (2*X) ≤ 2*log X := by
    rw [log_mul (by norm_num) p.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine (prime_smoothing_error xp.le w.1 w.2.1).trans ?_
  calc
    _ ≤ 4 * primeWidth X G * (2*log X)^2 := by
      exact mul_le_mul (by linarith [w.2.2])
        (pow_le_pow_left₀ (log_nonneg (by linarith)) u _) (sq_nonneg _)
        (mul_nonneg (by norm_num) w.1.le)
    _ = 16 * log X^(-(2*G+40)+2) := by rw [primeWidth,rpow_add lg,rpow_two]; ring
    _ ≤ log X * log X^(-(2*G+40)+2) := mul_le_mul_of_nonneg_right l (by positivity)
    _ = log X^(-(2*G+40)+2+1) := by rw [rpow_add lg _ 1,rpow_one,mul_comm]
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

theorem nonunit_log_error (G : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      X * (8*(1+log X)^2 * X^(-3/4:ℝ))^2 ≤ log X ^ (-G-10) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop (G+14) (by norm_num : (0:ℝ)<1/2)).bound
      (by norm_num : (0:ℝ)<1/1024)] with X xp l b
  have p : 0 < X := by linarith
  have lg := log_pos xp
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < log X^(G+14)),
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < X^(1/2:ℝ))] at b
  have h : X*(X^(-3/4:ℝ))^2 = (X^(1/2:ℝ))⁻¹ := by
    rw [← rpow_mul_natCast p.le,← rpow_neg p.le,show X * X^((-3/4:ℝ)*(↑(2:ℕ):ℝ)) =
      X^((-3/4:ℝ)*(↑(2:ℕ):ℝ)+1) by rw [rpow_add p,rpow_one,mul_comm]]
    norm_num
  calc
    _ ≤ X * (8*(2*log X)^2 * X^(-3/4:ℝ))^2 := by
      gcongr
      linarith
    _ = 1024 * log X^4 * (X^(1/2:ℝ))⁻¹ := by rw [← h]; ring
    _ ≤ _ := by
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),show (-G-10:ℝ) = -(G+10) by ring,
        rpow_neg lg.le,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_assoc,
        ← rpow_natCast (log X) 4,← rpow_add lg,show ((4:ℕ):ℝ)+(G+10) = G+14 by push_cast; ring]
      linarith

def gaussFront (X η x : ℝ) :=
  ‖primeWave X x - smoothMangoldt (primeCutoff η) X x‖ + 8*(1+log X)^2 * X^(-3/4:ℝ)

lemma smooth_delta_continuous (X η : ℝ) :
    Continuous fun x => ‖primeWave X x - smoothMangoldt (primeCutoff η) X x‖ := by
  simp_rw [primeWave_eq,smoothMangoldt]
  unfold e
  fun_prop

theorem gauss_front_integral (g : 0 ≤ G) :
    ∀ᶠ X : ℝ in atTop, X * (∫ x in (0:ℝ)..1, gaussFront X (primeWidth X G) x ^ 2) ≤
      4 * log X ^ (-G-10) := by
  filter_upwards [eventually_gt_atTop 1,smoothing_log_error g,nonunit_log_error G]
    with X xp sm nu
  let η := primeWidth X G
  let d := fun x => ‖primeWave X x - smoothMangoldt (primeCutoff η) X x‖
  let u := 8*(1+log X)^2 * X^(-3/4:ℝ)
  have hc : Continuous d := smooth_delta_continuous _ _
  have h : (∫ x in (0:ℝ)..1, (d x + u)^2) ≤ ∫ x in (0:ℝ)..1, 2*(d x)^2 + 2*u^2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((show Continuous (fun x => (d x+u)^2) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x => 2*(d x)^2+2*u^2) by fun_prop).intervalIntegrable _ _) ?_
    exact fun x _ => by nlinarith [sq_nonneg (d x-u)]
  rw [intervalIntegral.integral_add
    ((show Continuous (fun x => 2*(d x)^2) by fun_prop).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    sub_zero,one_smul] at h
  refine (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ X)).trans ?_
  change X * (∫ x in (0:ℝ)..1, d x ^ 2) ≤ _ at sm
  change X * u^2 ≤ _ at nu
  linarith

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X G B η θ ν δ σ A C x : ℝ} {i : ℕ}

/-! ### GaussEndpoint -/

/-- The two remaining error terms are the high-frequency tail and
    the contribution of deleted tiny coefficients, for the assigned tile. -/
def tileComparison (q a i : ℕ) [NeZero q] (X η B σ x : ℝ) : Prop :=
  let ξ := arcOffsetX X (q,a) x
  let F := (2:ℝ)^i
  ‖primeWave X x‖ ≤
    (gaussFront X η x + ‖arcHigh q a (primeCutoff_smooth η) X η ξ F B‖ +
      ‖arcTiny q a X η ξ F B‖) +
    (‖arcChosenSum q a X η ξ F B σ‖ + ‖arcOtherSum q a X η ξ F B σ‖)

theorem SelectedBoxes.on_tile (b : SelectedBoxes B X δ θ ν σ A C)
    (xp : 1 < X) (hp : 0 < η) (hu : η ≤ 1)
    (ha : (q,a) ∈ arcList X) (t : x ∈ scaleTile X (q,a) i) :
    tileComparison q a i X η B σ x := by
  have h : (q:ℝ)*2^i ≤ X^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    exact tile_size ha t
  exact SelectedBoxes.gauss_point b xp hp hu (one_le_pow₀ (by norm_num)) h
    (arcList_iff.mp ha).2.2 x

structure GaussReduction (X G B δ θ ν σ A C : ℝ) : Prop where
  scale : 1 < X
  width : 0 < primeWidth X G ∧ primeWidth X G ≤ 1
  boxes : SelectedBoxes B X δ θ ν σ A C
  front : X * (∫ x in (0:ℝ)..1, gaussFront X (primeWidth X G) x ^ 2) ≤
    4 * log X ^ (-G-10)
  point : ∀ (q a i : ℕ) [NeZero q], (q,a) ∈ arcList X → ∀ x ∈ scaleTile X (q,a) i,
    tileComparison q a i X (primeWidth X G) B σ x

theorem GaussReduction.cover (r : GaussReduction X G B δ θ ν σ A C)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ q a i : ℕ, ∃ _inst : NeZero q, (q,a) ∈ arcList X ∧
      i ∈ range (depth X+1) ∧ x ∈ scaleTile X (q,a) i ∧
      tileComparison q a i X (primeWidth X G) B σ x := by
  obtain ⟨⟨q,a⟩,h,j,m,t⟩ := tile_cover r.scale.le hx
  have p : 1 ≤ q := (arcList_iff.mp h).1.1
  let inst : NeZero q := ⟨by omega⟩
  exact ⟨q,a,j,inst,h,m,t,r.point q a j h x t⟩

/-- Fixed-level arithmetic reduction, with the actual smooth cutoff,
    every assigned arc and the finite selection already instantiated. -/
theorem improvedGauss (g : 0 ≤ G) (bp : 0 ≤ B) (t : θ < 1/2) :
    ∃ ν δ σ A C : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ θ < (ν+θ)/2 ∧
      0 < δ ∧ 0 < σ ∧ 1 ≤ A ∧ 0 ≤ C ∧
      ∀ᶠ X in atTop, GaussReduction X G B δ θ ν σ A C := by
  obtain ⟨ν,δ,σ,A,C,h,n,v,dp,sp,_,ap,cp,b⟩ := improvedSelection bp t
  refine ⟨ν,δ,σ,A,C,h,n,v,dp,sp,ap,cp,?_⟩
  filter_upwards [eventually_gt_atTop 1,primeWidth_bounds g,b,gauss_front_integral g]
    with X xp w z u
  refine ⟨xp,⟨w.1,w.2.1⟩,z,u,?_⟩
  intro q a i inst ha x hx
  exact SelectedBoxes.on_tile z xp w.1 w.2.1 ha hx

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

/-! ### GaussAmplitude -/

def stepSlope (r x : ℝ) : ℂ := (↑(32*arcShape r x : ℝ) : ℂ)
def stepBend (r x : ℝ) : ℂ := (↑(32*(32*arcShape r x) : ℝ) : ℂ)

lemma stepSlope_weight (r : ℝ) : Weight (stepSlope r) (stepBend r) := by
  refine ⟨fun x _ => ((arcShape_deriv r x).const_mul 32).ofReal_comp,?_⟩
  unfold stepBend arcShape
  fun_prop

lemma step_comp_weight {w : ℝ → ℂ} (h : ContDiff ℝ ∞ w) (r : ℝ) :
    Weight (fun x => w (arcShape r x)) (fun x => stepSlope r x * deriv w (arcShape r x)) := by
  obtain ⟨m,p,_⟩ := contDeriv h
  constructor
  · intro x _
    simpa only [Function.comp_def,Complex.real_smul,stepSlope]
      using! (m _).scomp x (arcShape_deriv r x)
  · have := p.continuous
    unfold stepSlope arcShape
    fun_prop

def shapeCap : ℝ := 1024 * (3072 * exp 64)

lemma stepSlope_bounds {r x : ℝ} (p : 0 < r) (h : r ≤ 3072) (hx : x ∈ compactRange) :
    ‖stepSlope r x‖ ≤ shapeCap ∧ ‖stepBend r x‖ ≤ shapeCap := by
  have a : 0 ≤ arcShape r x := by unfold arcShape; positivity
  have m : arcShape r x ≤ 3072 * exp 64 :=
    mul_le_mul h (exp_le_exp.mpr (by linarith [hx.2])) (exp_pos _).le (by norm_num)
  simp only [stepSlope,stepBend,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 32*arcShape r x),
    abs_of_nonneg (by positivity : 0 ≤ 32*(32*arcShape r x)),shapeCap]
  constructor <;> linarith

lemma primeCutoff_three :
    ∃ D : ℝ, 0 < D ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ x,
      ‖primeCutoff η x‖ ≤ D/η^2 ∧ ‖deriv (primeCutoff η) x‖ ≤ D/η^2 ∧
        ‖deriv (deriv (primeCutoff η)) x‖ ≤ D/η^2 := by
  obtain ⟨C,p,h⟩ := primeCutoff_derivatives 1
  obtain ⟨E,t,b⟩ := primeCutoff_derivatives 2
  refine ⟨1+C+E,by positivity,fun η hp hu x => ?_⟩
  have a := h η hp x
  have d := b η hp x
  simp only [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero,pow_one] at a d
  refine ⟨(primeCutoff_bounds hp hu x).1.trans ((le_div_iff₀ (by positivity)).mpr ?_),
    a.trans ((div_le_div_iff₀ hp (by positivity)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left (show η^2 ≤ η by nlinarith) p.le])),
    d.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  nlinarith

lemma smooth_arc_two {w : ℝ → ℂ} (h : ContDiff ℝ ∞ w) :
    ∃ D : ℝ, 0 < D ∧ Nonempty (ArcTwo w D) := by
  obtain ⟨p,q,d,b⟩ := contDeriv h
  obtain ⟨p₁,q₁,d₁,b₁⟩ := contDeriv q
  obtain ⟨_,_,d₂,b₂⟩ := contDeriv q₁
  refine ⟨max 1 (max d (max d₁ d₂)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    ⟨⟨_,⟨fun x _ => p x,q.continuous.continuousOn⟩,_,⟨fun x _ => p₁ x,
      q₁.continuous.continuousOn⟩,?_⟩⟩⟩
  intro x hx
  have a : x ∈ wideRange := ⟨by linarith [hx.1],hx.2⟩
  exact ⟨(b x a).trans (by simp),(b₁ x a).trans (by simp),(b₂ x a).trans (by simp)⟩

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X W η : ℝ}

/-! ### GaussArcWeight -/

theorem cutoff_shape_two :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 0 < r → r ≤ 3072 → ∀ η : ℝ, 0 < η → η ≤ 1 →
      Nonempty (ArcTwo (fun x => primeCutoff η (arcShape r x)) (D/η^2)) := by
  obtain ⟨C,p,h⟩ := primeCutoff_three
  have pos : 0 < shapeCap := by unfold shapeCap; positivity
  refine ⟨(1+shapeCap+shapeCap^2)*C,by positivity,?_⟩
  intro r rp ru η hp hu
  have a := step_comp_weight (primeCutoff_smooth η) r
  have b := step_comp_weight (contDeriv (primeCutoff_smooth η)).2.1 r
  have m := (stepSlope_weight r).arcMul b
  refine ⟨⟨_,a,_,m,?_⟩⟩
  intro x hx
  obtain ⟨v,t⟩ := stepSlope_bounds rp ru hx
  obtain ⟨h₀,h₁,h₂⟩ := h η hp hu (arcShape r x)
  have c : 0 < C/η^2 := by positivity
  rw [mul_div_assoc]
  refine ⟨h₀.trans ?_,(arc_mul_bound v h₁).trans ?_,?_⟩
  · exact le_mul_of_one_le_left c.le (by nlinarith [sq_nonneg shapeCap])
  · exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg shapeCap]) c.le
  · refine (norm_add_le ..).trans ((add_le_add (arc_mul_bound t h₁)
      (arc_mul_bound v (arc_mul_bound v h₂))).trans ?_)
    rw [← mul_assoc,← add_mul,← sq]
    exact mul_le_mul_of_nonneg_right (by linarith) c.le

theorem prime_arc_two :
    ∃ D : ℝ, 0 < D ∧ ∀ X W η : ℝ, 0 < X → 0 < W → W ≤ 3072*X → 0 < η → η ≤ 1 →
      Nonempty (ArcTwo (arcShift (primeCutoff η) X W) (D/η^2)) := by
  let a := fun x : ℝ => (logWindow (x-2):ℂ)
  have ac : ContDiff ℝ ∞ a := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact complex_lift ((logWindow_smooth.comp
      (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x-2))).contDiffAt)
  obtain ⟨C,p,⟨t⟩⟩ := smooth_arc_two ac
  obtain ⟨D,d,m⟩ := cutoff_shape_two
  refine ⟨4*C*D,by positivity,fun X W η xp wp wu hp hu => ?_⟩
  obtain ⟨u⟩ := m (W/X) (by positivity) ((div_le_iff₀ xp).mpr wu) η hp hu
  have e : arcShift (primeCutoff η) X W =
      fun x => a x * primeCutoff η (arcShape (W/X) x) := by
    ext x
    simp only [arcShift,logTest,a,arcShape,div_mul_eq_mul_div]
  rw [e,mul_div_assoc]
  exact ⟨t.mul u⟩

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X W B F G t : ℝ} {j : ℤ}

/-! ### GaussKernelHigh -/

lemma gauss_nonstationary (xp : 0 < X) (wp : 0 < W) (wu : W ≤ 3072*X)
    (fp : 1 ≤ F) (tu : |t| ≤ 2*F)
    (l : 64*2*3072*exp 64 ≤ log X^B)
    (h : (windowHeight X F B:ℝ) < |(j:ℝ)|) :
    64*|t*(W/X)| * exp 64 ≤ |(j:ℝ)| := by
  have p : 0 < F := by linarith
  have tb : |t*(W/X)| ≤ 2*F*3072 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < W/X)]
    exact mul_le_mul tu ((div_le_iff₀ xp).mpr wu) (by positivity) (by positivity)
  calc
    _ ≤ 64*(2*F*3072) * exp 64 := by gcongr
    _ = F * (64*2*3072*exp 64) := by ring
    _ ≤ F * log X^B := mul_le_mul_of_nonneg_left l p.le
    _ ≤ _ := (Nat.le_ceil _).trans h.le

/-- The constant is independent of B,G. The power is precisely twice the
    reciprocal-width exponent, uniform over all effective boxes. -/
theorem prime_kernel_high :
    ∃ C : ℝ, 0 < C ∧ ∀ G : ℝ, 0 ≤ G → ∀ B : ℝ, 0 < B → ∀ᶠ X : ℝ in atTop,
      ∀ W F t : ℝ, 0 < W → W ≤ 3072*X → 1 ≤ F → |t| ≤ 2*F →
        ∀ j : ℤ, (windowHeight X F B:ℝ) < |(j:ℝ)| →
          ‖arcKernel (primeCutoff_smooth (primeWidth X G)) X W j t‖ ≤
            C * log X ^ (4*G+80) / (j:ℝ)^2 := by
  obtain ⟨D,p,d⟩ := prime_arc_two
  refine ⟨2^67*D,by positivity,fun G g B b => ?_⟩
  filter_upwards [eventually_gt_atTop 1,primeWidth_bounds g,
    ((tendsto_rpow_atTop b).comp tendsto_log_atTop).eventually
      (eventually_ge_atTop (64*2*3072*exp 64)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X xp v h l
  intro W F t wp wu fp tu j hj
  have q : 0 < X := by linarith
  obtain ⟨u⟩ := d X W _ q wp wu v.1 v.2.1
  have jp : 1 ≤ |(j:ℝ)| :=
    (one_le_mul_of_one_le_of_one_le fp (one_le_rpow l b.le)).trans
      ((Nat.le_ceil _).trans hj.le)
  refine (arcKernel_high (primeCutoff_smooth _) u jp
    (gauss_nonstationary q wp wu fp tu h hj)).trans_eq ?_
  rw [primeWidth,rpow_neg (log_pos xp).le,inv_pow,div_inv_eq_mul,← rpow_mul_natCast (log_pos xp).le,
    show (2*G+40)*((2:ℕ):ℝ) = 4*G+80 by push_cast; ring,← mul_assoc]

end

end GoldbachReview
end
