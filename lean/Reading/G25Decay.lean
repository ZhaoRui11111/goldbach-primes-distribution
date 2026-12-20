import G24Spectrum

/-! # 25　傅里叶远尾

用半个波长平移与切点计数控制裁剪余项，无条件证明式 (2)。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace GoldbachReview

open Finset
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
open MeasureTheory

section
variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}

/-! ### TailJumps -/

def tailStep (h z : ℝ) : ℝ → ℝ :=
  (Set.Icc (z-h) z).indicator (fun _ => (1:ℝ))

def tailVisits (S : Finset ℝ) (h x : ℝ) := ∑ z ∈ S, tailStep h z x

lemma tail_step_nn (h z x : ℝ) : 0 ≤ tailStep h z x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma tail_step_integral (hp : 0 ≤ h) (z : ℝ) :
    Integrable (tailStep h z) ∧ (∫ x, tailStep h z x) = h := by
  unfold tailStep
  refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne),?_⟩
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    sub_sub_cancel,max_eq_left hp,smul_eq_mul,mul_one]

lemma tail_visits_integral (S : Finset ℝ) (hp : 0 ≤ h) :
    IntegrableOn (tailVisits S h) shiftDomain ∧
      (∫ x in shiftDomain, tailVisits S h x) ≤ S.card * h := by
  have i : Integrable (tailVisits S h) :=
    integrable_finsetSum _ (fun z _ => (tail_step_integral hp z).1)
  refine ⟨i.integrableOn,(setIntegral_le_integral i
    (Eventually.of_forall fun x => sum_nonneg fun _ _ => tail_step_nn ..)).trans_eq ?_⟩
  unfold tailVisits
  rw [integral_finsetSum _ (fun z _ => (tail_step_integral hp z).1)]
  simp only [fun z => (tail_step_integral hp z).2,sum_const,nsmul_eq_mul]

/-- A segment avoiding all cuts, including the period endpoint, stays inside
    the same assignment. The exceptional segments are charged individually. -/
lemma tail_jump (S : Finset ℝ) (lp : 0 ≤ L) (mp : 0 ≤ M)
    (bounded : ∀ x, 0 ≤ U x ∧ U x ≤ M)
    (lip : ∀ x ∈ shiftDomain, ∀ y ∈ shiftDomain, x ≤ y →
      (∀ z ∈ Set.Icc x y, z ∉ S) → |U x - U y| ≤ L*(y-x))
    (hp : 0 ≤ h) (hx : x ∈ shiftDomain) :
    |U x - U (x+h)| ≤ L*h + M*tailVisits (insert 1 S) h x := by
  by_cases hit : ∃ z ∈ insert (1:ℝ) S, z ∈ Set.Icc x (x+h)
  · obtain ⟨z,hz,l,r⟩ := hit
    have c : 1 ≤ tailVisits (insert 1 S) h x := by
      refine le_trans ?_ (single_le_sum (f:=fun a => tailStep h a x)
        (fun _ _ => tail_step_nn ..) hz)
      rw [tailStep,Set.indicator_of_mem (show x ∈ Set.Icc (z-h) z from
        ⟨by linarith,l⟩)]
    refine le_trans ?_ (le_add_of_nonneg_of_le (mul_nonneg lp hp)
      (le_mul_of_one_le_right mp c))
    exact abs_sub_le_iff.mpr ⟨sub_le_self _ (bounded _).1 |>.trans (bounded _).2,
      sub_le_self _ (bounded _).1 |>.trans (bounded _).2⟩
  have hy : x+h ∈ shiftDomain :=
    ⟨add_pos_of_pos_of_nonneg hx.1 hp,le_of_not_gt fun z =>
      hit ⟨1,mem_insert_self ..,hx.2,z.le⟩⟩
  have b := lip x hx (x+h) hy (le_add_of_nonneg_right hp)
    (fun z hz m => hit ⟨z,mem_insert_of_mem m,hz⟩)
  rw [add_sub_cancel_left] at b
  exact b.trans (le_add_of_nonneg_right (mul_nonneg mp
    (sum_nonneg fun _ _ => tail_step_nn ..)))

/-! ### TailFourier -/

lemma tail_half_sign (nz : k ≠ 0) :
    e (-(k*(1/(2*(k.natAbs:ℝ))))) = -1 := by
  have eq : e (1/2) = -1 := by
    unfold e
    have u : (2:ℂ)*π*((1/2:ℝ):ℂ)*Complex.I = π*Complex.I := by push_cast; ring
    rw [u,Complex.exp_pi_mul_I]
  have n : (k:ℝ) ≠ 0 := by exact_mod_cast nz
  rw [show (k.natAbs:ℝ) = |(k:ℝ)| by simp]
  rcases lt_or_gt_of_ne n with m|m
  · rw [abs_of_neg m,show -((k:ℝ)*(1/(2* -(k:ℝ)))) = 1/2 by field_simp,eq]
  · rw [abs_of_pos m,show (k:ℝ)*(1/(2*(k:ℝ))) = 1/2 by field_simp,e_neg,eq]
    simp

lemma tail_coeff_shift (per : Function.Periodic U 1) (iu : IntegrableOn U shiftDomain)
    (k : ℤ) (sign : e (-((k:ℝ)*h)) = -1) :
    (∫ x in shiftDomain, ((U x - U (x+h):ℝ):ℂ)*e (-((k:ℝ)*x))) =
      2 * minorCoeff U k := by
  let f := fun x => (U x:ℂ)*e (-((k:ℝ)*x))
  have p : Function.Periodic f 1 := by
    intro x
    simp only [f,per x,show -((k:ℝ)*(x+1)) = -(k*x)+((-k:ℤ):ℝ) by push_cast; ring,e_add_int]
  have a : (∫ x in shiftDomain, f (x+h)) = ∫ x in shiftDomain, f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right,zero_add,add_comm 1 h,
      integral_add_one_eq_of_periodic _ p,intervalIntegral.integral_of_le zero_le_one]
  have b (x : ℝ) : (U (x+h):ℂ) * e (-(k*x)) = - f (x+h) := by
    rw [show f (x+h) = (U (x+h):ℂ)*e (-(k*(x+h))) from rfl,
      show -((k:ℝ)*(x+h)) = -(k*x)+ -(k*h) by ring,e_add,sign]
    ring
  have v : (∫ x in shiftDomain, (U (x+h):ℂ)*e (-(k*x))) = -minorCoeff U k := by
    simp_rw [b]
    rw [integral_neg,a]
    rfl
  simp only [Complex.ofReal_sub,sub_mul]
  rw [integral_sub (minor_coeff_int iu k) (minor_coeff_int (shift_int per iu h) k),v,
    minorCoeff]
  ring

theorem tail_decay (S : Finset ℝ) (lp : 0 ≤ L) (mp : 0 ≤ M)
    (per : Function.Periodic U 1) (mu : Measurable U)
    (bounded : ∀ x, 0 ≤ U x ∧ U x ≤ M)
    (lip : ∀ x ∈ shiftDomain, ∀ y ∈ shiftDomain, x ≤ y →
      (∀ z ∈ Set.Icc x y, z ∉ S) → |U x - U y| ≤ L*(y-x))
    (price : L + M*((S.card:ℝ)+1) ≤ X^10) : FarDecay X U := by
  intro k large
  have kp : 0 < (k.natAbs:ℝ) := (by positivity : 0 ≤ X^40).trans_lt large
  have kn : k ≠ 0 := by intro e; simp [e] at kp
  let h := 1 / (2*(k.natAbs:ℝ))
  have hp : 0 ≤ h := by unfold h; positivity
  have iu : IntegrableOn U shiftDomain := by
    have m : IntegrableOn (fun _ : ℝ => M) shiftDomain :=
      integrableOn_const measure_Ioc_lt_top.ne
    exact m.mono' mu.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (bounded x).1]; exact (bounded x).2)
  obtain ⟨iv,b⟩ := tail_visits_integral (insert 1 S) hp
  have ic : IntegrableOn (fun _ : ℝ => L*h) shiftDomain :=
    integrableOn_const measure_Ioc_lt_top.ne
  have e : ‖2 * minorCoeff U k‖ ≤
      ∫ x in shiftDomain, L*h + M*tailVisits (insert 1 S) h x := by
    rw [← tail_coeff_shift (h:=h) per iu k (tail_half_sign kn)]
    refine norm_integral_le_of_norm_le (ic.add (iv.const_mul M)) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet shiftDomain from measurableSet_Ioc)]
      with x hx
    rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact tail_jump S lp mp bounded lip hp hx
  rw [norm_mul,Complex.norm_ofNat,integral_add ic (iv.const_mul M),setIntegral_const,integral_const_mul,
    Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,one_smul] at e
  have c : ((insert (1:ℝ) S).card:ℝ) ≤ S.card+1 := by exact_mod_cast card_insert_le 1 S
  have d := b.trans (mul_le_mul_of_nonneg_right c hp)
  have t := (add_le_add le_rfl (mul_le_mul_of_nonneg_left d mp) :
    L*h + _ ≤ _)
  calc
    _ ≤ 2*‖minorCoeff U k‖ := by linarith [norm_nonneg (minorCoeff U k)]
    _ ≤ (L+M*((S.card:ℝ)+1))*h := (e.trans t).trans_eq (by ring)
    _ ≤ X^10*h := mul_le_mul_of_nonneg_right price hp
    _ ≤ _ := by
      rw [show X^10*h = X^10/(2*k.natAbs) by unfold h; ring]
      exact div_le_div_of_nonneg_left (by positivity) kp (by linarith)

/-! ### TailKernel -/

lemma tail_wave (b x y : ℝ) :
    ‖e (b*x)-e (b*y)‖ ≤ 2*π*|b| * |x-y| := by
  have t : ‖majorWave b x - majorWave b y‖ ≤ 2*π*|b| * ‖x-y‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hasDerivAt_e_mul b z).differentiableAt)
      (fun z _ => (major_wave_deriv_norm b z).le) (Set.mem_univ y) (Set.mem_univ x)
  rwa [Real.norm_eq_abs] at t

def tailKernelCost : ℝ := 2*π*(3072*exp 16)

lemma tail_kernel (xp : 0 < X) (wp : 0 < W) (wu : W ≤ 3072*X)
    (hp : 0 < η) (hu : η ≤ 1) (j : ℤ) (x y : ℝ) :
    ‖arcKernel (primeCutoff_smooth η) X W j x - arcKernel (primeCutoff_smooth η) X W j y‖ ≤
      tailKernelCost*|x-y| := by
  let w := primeCutoff η
  let G := fun t u : ℝ => logTest w X W u * e (((-j:ℤ):ℝ)*u) * e (t*(W/X*exp (32*u)))
  have i (t : ℝ) : Integrable (G t) := by
    have c : Continuous (logTest w X W) := (logTest_smooth (primeCutoff_smooth η) X W).continuous
    have l : Continuous (G t) := by unfold G e; fun_prop
    refine l.integrable_of_hasCompactSupport ?_
    exact ((logTest_compact w X W).mul_right (f':=fun u => e (((-j:ℤ):ℝ)*u))).mul_right
      (f':=fun u => e (t*(W/X*exp (32*u))))
  rw [arcKernel_integral,arcKernel_integral,← integral_sub (i x) (i y)]
  let S := Set.Icc (-(1/2:ℝ)) (1/2)
  have c : IntegrableOn (fun _ : ℝ => tailKernelCost*|x-y|) S :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine le_trans (norm_integral_le_of_norm_le
    ((integrable_indicator_iff (show MeasurableSet S from measurableSet_Icc)).mpr c) ?_) ?_
  swap
  · unfold S
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc]
    norm_num
  filter_upwards with u
  by_cases m : u ∈ S
  · have b : W/X * exp (32*u) ≤ 3072*exp 16 :=
      mul_le_mul ((div_le_iff₀ xp).mpr wu) (exp_le_exp.mpr
        (by linarith [show u ≤ 1/2 from m.2])) (by positivity) (by norm_num)
    rw [Set.indicator_of_mem m]
    unfold G
    rw [← mul_sub,norm_mul,norm_mul,norm_e,mul_one]
    have a : ‖logTest w X W u‖ ≤ 1 :=
      norm_logTest (fun t => (primeCutoff_bounds hp hu t).1) X W u
    refine (mul_le_of_le_one_left (norm_nonneg _) a).trans ?_
    rw [mul_comm x,mul_comm y]
    refine (tail_wave _ x y).trans ?_
    rw [abs_of_pos (by positivity : 0 < W/X*exp (32*u))]
    unfold tailKernelCost
    gcongr
  have o : 1/2 ≤ |u| := le_of_not_gt fun p => m (_root_.abs_le.mp p.le)
  simp only [G,logTest_support w X W o,zero_mul,sub_zero,norm_zero,Set.indicator_of_notMem m,
    le_refl]

/-! ### TailScale -/

def tailKeyCost (X : ℝ) := (300*(1+log X))^10

structure TailScale (X B : ℝ) : Prop where
  large : 8388608 ≤ X
  allowance : Allowance X (X^(1/2:ℝ))
  height : ∀ (q : ℕ) [NeZero q] (F : ℝ), 1 ≤ F → (q:ℝ)*F ≤ X^(1/2:ℝ) →
    HeightWindow q (windowHeight X F B) X (X^(1/2:ℝ)) (q*F)
  kernel : tailKernelCost ≤ X
  source : fixedLoss X ≤ X
  keys : tailKeyCost X ≤ X
  fold : foldCost X ≤ X

lemma tail_log_cost {f : ℝ → ℝ} (p : LogBound f) : ∀ᶠ X : ℝ in atTop, f X ≤ X := by
  obtain ⟨C,_,b⟩ := p
  filter_upwards [b,shift_log_absorb C zero_lt_one] with X h l
  exact h.2.trans (by simpa using l)

lemma tail_scale_eventually (bp : 0 ≤ B) : ∀ᶠ X : ℝ in atTop, TailScale X B := by
  have d : LogBound fixedLoss := (LogBound.const (show
      0 ≤ sieveConst * (8388608+1) * 8388608 by have := sieveConst_pos; positivity)).mul
    meanLoss_bound
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have r : LogBound tailKeyCost :=
    ((LogBound.const (by norm_num : (0:ℝ) ≤ 300)).mul l).pow 10
  have e : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [eventually_ge_atTop 8388608,eventuallyAllowance e le_rfl,
    window_eventually bp e,eventually_ge_atTop tailKernelCost,
    tail_log_cost d,tail_log_cost r,tail_log_cost foldCost_log] with X a b c k f m n
  exact ⟨a,b,c,k,f,m,n⟩

lemma TailScale.scale (h : TailScale X B) : 1 < X := h.allowance.scale

lemma TailScale.pos (h : TailScale X B) : 0 < X := zero_lt_one.trans h.scale

lemma tail_source_limit (xp : 1 < X) (fp : 1 ≤ F) : (maxSource X F:ℝ) ≤ X :=
  (le_mul_of_one_le_right (Nat.cast_nonneg _) fp).trans
    ((from_window xp fp le_rfl).trans (rpow_le_self_of_one_le xp.le (by norm_num)))

end

section

/-! ### TailLayer -/

variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}

variable {s : Finset ℕ} {a : ℕ → ArithmeticFunction ℝ} {d : ℕ → ℕ}
  {f q J : ℕ} [NeZero q] [NeZero f] {u : Indices s} {z : Sample f}

lemma tail_layer_significant (m : z ∈ sampleLayer f J s d a standardCutoff_smooth X u) :
    z ∈ significant f J s d a standardCutoff X :=
  (mem_filter.mp (mem_filter.mp m).1).1

lemma TailScale.layer_size (h : TailScale X B) (fp : 1 ≤ F) (ef : f ≤ maxSource X F)
    (s : Finset ℕ) (d : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ) (u : Indices s) :
    ((sampleLayer f (windowHeight X F B) s d a standardCutoff_smooth X u).card:ℝ) ≤
    3*X := by
  have hw := h.height f F fp (from_window h.scale fp ef)
  have ht : Heights (sampleLayer f (windowHeight X F B) s d a standardCutoff_smooth X u)
      (windowHeight X F B) :=
    fun _ m => (significant_iff.mp (tail_layer_significant m)).1
  have t := hw.height
  rw [← sqrt_eq_rpow,mul_self_sqrt h.pos.le] at t
  exact (ht.size hw.j1).trans (mul_le_mul_of_nonneg_left t (by norm_num))

lemma TailScale.coeff (h : TailScale X B) (fp : 1 ≤ F) (ef : f ≤ maxSource X F)
    (hs : s.card ≤ 10) (act : Active s d X η)
    (kind : ∀ i ∈ s, InputKind (muCut X) (a i))
    (m : z ∈ sampleLayer f J s d a standardCutoff_smooth X u) :
    ‖boxCoeff s d a standardCutoff X z‖ ≤ X := by
  have b := h.allowance
  have p := fixed_source_mass hs act b.logsOnly (by linarith [b.budget,b.big])
    h.large fp kind standardCutoff z.2
  have c : (toSource z).1 ∈ fixedSources (maxSource X F) :=
    fixedSources_mem.mpr ⟨⟨NeZero.one_le (n:=f),ef⟩,(significant_iff.mp (tail_layer_significant m)).2.1⟩
  have t : ‖boxCoeff s d a standardCutoff X z‖^2 ≤ X :=
    (single_le_sum (f:=fun i => ‖sourceCoeff s d a standardCutoff X (i,z.2)‖^2)
      (fun _ _ => sq_nonneg _) c).trans (p.trans h.source)
  nlinarith only [t,h.scale,sq_nonneg (‖boxCoeff s d a standardCutoff X z‖-1)]

lemma TailScale.factor (h : TailScale X B) (fp : 1 ≤ F) (ef : f ≤ maxSource X F)
    (dv : f ∣ q) (b : ℕ)
    (m : z ∈ sampleLayer f J s d a standardCutoff_smooth X u) :
    ‖arcFactor q b (toSource z).1‖ ≤ X := by
  have c : (toSource z).1 ∈ arcSources q :=
    arcSources_mem.mpr ⟨dv,(significant_iff.mp (tail_layer_significant m)).2.1⟩
  refine (arcFactor_bound c b).trans ((div_le_self (sqrt_nonneg _)
    (show (1:ℝ) ≤ q.totient by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))).trans ?_)
  have r : (f:ℝ) ≤ X := (Nat.cast_le.mpr ef).trans (tail_source_limit h.scale fp)
  exact (sqrt_le_sqrt r).trans (by rw [sqrt_eq_rpow]; exact rpow_le_self_of_one_le h.scale.le (by norm_num))

end

section
variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}

/-! ### TailRest -/

lemma tail_sum {ι : Type*} {C : ℝ} (S : Finset ι) (a b : ι → ℂ)
    (c : (S.card:ℝ) ≤ C) (lp : 0 ≤ L) (v : ∀ i ∈ S, ‖a i-b i‖ ≤ L) :
    ‖(∑ i ∈ S, a i) - ∑ i ∈ S, b i‖ ≤ C*L := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum v).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right c lp

variable {s : Finset ℕ} {a : ℕ → ArithmeticFunction ℝ} {d : ℕ → ℕ}
  {f q : ℕ} [NeZero q] [NeZero f]

theorem TailScale.response (h : TailScale X B) (fp : 1 ≤ F) (ef : f ≤ maxSource X F)
    (dv : f ∣ q) (hs : s.card ≤ 10) (act : Active s d X η) (hp : 0 < η) (hu : η ≤ 1)
    (kind : ∀ i ∈ s, InputKind (muCut X) (a i))
    (u : Indices s) (b : ZMod q) (x y : ℝ) :
    let R := arcResponse q (sampleLayer f (windowHeight X F B) s d a standardCutoff_smooth X u)
      (boxCoeff s d a standardCutoff X)
      (arcKernel (primeCutoff_smooth η) X (volumeScale s d)) b
    ‖R x - R y‖ ≤ 3*X^4*|x-y| := by
  have p := h.pos
  dsimp only [arcResponse]
  rw [show 3*X^4*|x-y| = 3*X*(X*X*(X*|x-y|)) by ring]
  refine tail_sum _ _ _ (h.layer_size fp ef s d a u) (by positivity) ?_
  intro z m
  rw [← mul_sub,norm_mul,norm_mul]
  have e := (tail_kernel h.pos (zero_lt_one.trans_le (volume_one s d)) act.2 hp hu z.2 x y).trans
    (mul_le_mul_of_nonneg_right h.kernel (abs_nonneg _))
  exact mul_le_mul (mul_le_mul (h.factor fp ef dv b.val m) (h.coeff fp ef hs act kind m)
    (norm_nonneg _) p.le) e (norm_nonneg _) (by positivity)

theorem TailScale.rest (h : TailScale X B) (fp : 1 ≤ F)
    (hs : s.card ≤ 10) (act : Active s d X η) (hp : 0 < η) (hu : η ≤ 1)
    (kind : ∀ i ∈ s, InputKind (muCut X) (a i))
    (b : ℕ) (σ x y : ℝ) :
    let R := arcRest q b s d a standardCutoff_smooth X F B σ
      (arcKernel (primeCutoff_smooth η) X (volumeScale s d))
    ‖R x - R y‖ ≤ 3*X^6*|x-y| := by
  have p := h.pos
  have w : (((range (maxSource X F)).filter (fun i => i+1 ∣ q)).card:ℝ) ≤ X := by
    refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
    rw [card_range]
    exact tail_source_limit h.scale fp
  have d' (t : ℝ) : ((leftKeys s d X t σ).card:ℝ) ≤ X :=
    (Nat.cast_le.mpr (card_filter_le ..)).trans ((layer_count hs h.scale).trans h.keys)
  dsimp only [arcRest]
  rw [show 3*X^6*|x-y| = X*(X*(3*X^4*|x-y|)) by ring]
  refine tail_sum _ _ _ w (by positivity) ?_
  intro i hi
  obtain ⟨m,dv⟩ := mem_filter.mp hi
  refine tail_sum _ _ _ (d' _) (by positivity) ?_
  exact fun u _ => h.response fp (mem_range.mp m) dv hs act hp hu kind u (b:ZMod q) x y

end

section
variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}

/-! ### TailFold -/

lemma tail_five (a b c d f : ℂ) (mp : 0 ≤ M)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M)
    (hd : ‖d‖ ≤ M) (hf : ‖f‖ ≤ M) :
    ‖5*a - 10*b + 10*c - 5*d + f‖ ≤ 1024*M := by
  refine (norm_add_le ..).trans ?_
  refine (add_le_add (norm_sub_le ..) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (norm_sub_le ..) le_rfl) le_rfl) le_rfl).trans ?_
  simp only [norm_mul]
  norm_num
  linarith

lemma TailScale.fold_difference (h : TailScale X B) (η : ℝ) (mp : 0 ≤ M)
    (a b : BoxFunc) (cap : ∀ r, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X η,
      ‖a r u - b r u‖ ≤ M) :
    ‖arcFold X η a - arcFold X η b‖ ≤ X*M := by
  let g : BoxFunc := fun r u => a r u - b r u
  have e : arcFold X η a - arcFold X η b = arcFold X η g := by
    apply sub_eq_iff_eq_add.mpr
    rw [← arcFold_add]
    simp only [g,sub_add_cancel]
  have p (r : ℕ) (hr : r < 5) :
      ‖∑ u ∈ activeSet (slots r) (depth X) X η, g r u‖ ≤
        (8*(1+log X))^10 * M := by
    unfold g
    rw [sum_sub_distrib]
    exact tail_sum _ _ _ (active_count_log (slots_small hr) h.scale η) mp (cap r hr)
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.fold mp)
  rw [foldCost,mul_assoc]
  exact tail_five _ _ _ _ _ (by positivity) (p 0 (by decide))
    (p 1 (by decide)) (p 2 (by decide)) (p 3 (by decide)) (p 4 (by decide))

lemma TailScale.other (h : TailScale X B) (fp : 1 ≤ F) (hp : 0 < η) (hu : η ≤ 1)
    (q a : ℕ) [NeZero q] (σ x y : ℝ) :
    ‖arcOtherSum q a X η x F B σ - arcOtherSum q a X η y F B σ‖ ≤ 3*X^7*|x-y| := by
  have p := h.pos
  rw [show 3*X^7*|x-y| = X*(3*X^6*|x-y|) by ring]
  apply h.fold_difference η (by positivity)
  intro r hr u m
  exact h.rest (q:=q) fp (slots_small hr) (mem_filter.mp m).2 hp hu
    (fun i _ => ingredients_kind _ r i) a σ x y

/-! ### TailClip -/

lemma TailScale.c0 (h : TailScale X B) (hp : 0 < primeWidth X G) (hu : primeWidth X G ≤ 1)
    (σ : ℝ) (hx : x ∈ shiftDomain) (hy : y ∈ shiftDomain)
    (xy : x ≤ y) (no : ∀ z ∈ Set.Icc x y, z ∉ circleCuts X) :
    |circleWrap (circleOther X G B σ) x - circleWrap (circleOther X G B σ) y| ≤
      3*X^8*(y-x) := by
  have a : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have b : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
  obtain ⟨⟨q,n⟩,m,i,hi,t⟩ := tile_cover h.scale.le a
  have qp : 1 ≤ q := (arcList_iff.mp m).1.1
  let inst : NeZero q := ⟨by omega⟩
  have u := (tile_stable h.scale m hi xy no).mp t
  rw [circleWrap,circleWrap,periodPoint_self hx,periodPoint_self hy,circleOther,
    circlePart_on _ h.scale a m t,circlePart_on _ h.scale b m u]
  refine (abs_norm_sub_norm_le ..).trans ((h.other (F:=2^i) (one_le_pow₀ (by norm_num))
    hp hu q n σ _ _).trans_eq ?_)
  rw [show arcOffsetX X (q,n) x - arcOffsetX X (q,n) y = X*(x-y) by
    unfold arcOffsetX; ring,abs_mul,abs_of_pos h.pos,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr xy)]
  ring

lemma tail_clip {a b c d : ℝ} (aa : 0 ≤ a) (bb : 0 ≤ b) (cc : 0 ≤ c) (dd : 0 ≤ d)
    (am : a ≤ M) (bm : b ≤ M) (f : |a-b| ≤ L) (g : |c-d| ≤ L) :
    |min (a^2) (c^2) - min (b^2) (d^2)| ≤ 2*M*L := by
  have sq (u v : ℝ) (up : 0 ≤ u) (vp : 0 ≤ v) :
      min (u^2) (v^2) = (min u v)^2 := by
    rcases le_total u v with i|i
    · rw [min_eq_left i,min_eq_left (pow_le_pow_left₀ up i 2)]
    · rw [min_eq_right i,min_eq_right (pow_le_pow_left₀ vp i 2)]
  have e : |min a c - min b d| ≤ L := by
    rw [abs_sub_le_iff]
    have f' := abs_sub_le_iff.mp f
    have g' := abs_sub_le_iff.mp g
    constructor
    · rw [sub_le_iff_le_add,add_min]
      exact le_min ((min_le_left _ _).trans (sub_le_iff_le_add.mp f'.1))
        ((min_le_right _ _).trans (sub_le_iff_le_add.mp g'.1))
    · rw [sub_le_iff_le_add,add_min]
      exact le_min ((min_le_left _ _).trans (sub_le_iff_le_add.mp f'.2))
        ((min_le_right _ _).trans (sub_le_iff_le_add.mp g'.2))
  have z := add_nonneg (le_min aa cc) (le_min bb dd)
  rw [sq _ _ aa cc,sq _ _ bb dd,sq_sub_sq,abs_mul,abs_of_nonneg z]
  have bnd : min a c + min b d ≤ 2*M := by
    rw [two_mul]
    exact add_le_add ((min_le_left _ _).trans am) ((min_le_left _ _).trans bm)
  exact mul_le_mul bnd e (abs_nonneg _) (by linarith)

/-! ### TailPrime -/

lemma tail_prime_input (xp : 0 < X) {n : ℕ} (m : n ∈ Icc 1 ⌊2*X⌋₊) :
    ‖(ArithmeticFunction.vonMangoldt n:ℂ)‖ ≤ 2*X ∧ (n:ℝ) ≤ 2*X := by
  obtain ⟨l,r⟩ := mem_Icc.mp m
  have b : (n:ℝ) ≤ 2*X := (Nat.cast_le.mpr r).trans (Nat.floor_le (by positivity))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact ⟨ArithmeticFunction.vonMangoldt_le_log.trans
    ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)),b⟩

lemma tail_prime (xp : 0 < X) (x : ℝ) : ‖primeWave X x‖ ≤ 4*X := by
  rw [primeWave_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp,div_le_iff₀ xp]
  refine (norm_sum_le ..).trans ?_
  have p (n : ℕ) (m : n ∈ Icc 1 ⌊2*X⌋₊) :
      ‖(ArithmeticFunction.vonMangoldt n:ℂ)*e (n*x)‖ ≤ 2*X := by
    rw [norm_mul,norm_e,mul_one]
    exact (tail_prime_input xp m).1
  refine (sum_le_sum p).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ 2*X))
    (by positivity : 0 ≤ 2*X)).trans_eq ?_
  ring

lemma TailScale.prime_lip (h : TailScale X B) (xy : x ≤ y) :
    |‖primeWave X x‖ - ‖primeWave X y‖| ≤ 3*X^8*(y-x) := by
  have xp := h.pos
  have yp := sub_nonneg.mpr xy
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [primeWave_eq,primeWave_eq,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos xp,div_le_iff₀ xp]
  have c : ((Icc 1 ⌊2*X⌋₊).card:ℝ) ≤ 2*X := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  refine (tail_sum _ _ _ c (by positivity :
    0 ≤ 2*X*(2*π*(2*X)*(y-x))) ?_).trans ?_
  · intro n m
    rw [← mul_sub,norm_mul]
    obtain ⟨a,b⟩ := tail_prime_input xp m
    refine mul_le_mul a ((tail_wave _ x y).trans ?_) (norm_nonneg _) (by positivity)
    rw [Nat.abs_cast,abs_sub_comm,abs_of_nonneg yp]
    gcongr
  · have p : 16*π ≤ 3*X^6 := by
      have v := le_self_pow₀ h.scale.le (show (6:ℕ) ≠ 0 by decide)
      linarith [pi_lt_four,h.large]
    refine (show 2*X*(2*X*(2*π*(2*X)*(y-x))) =
      16*π*(X^3*(y-x)) by ring).le.trans ?_
    exact (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ X^3*(y-x))).trans_eq (by ring)

/-! ### TailCircle -/

lemma TailScale.cut_payment (h : TailScale X B) :
    24*X^9 + 16*X^2*(((circleCuts X).card:ℝ)+1) ≤ X^10 := by
  have xp := h.pos
  have c : ((circleCuts X).card:ℝ) ≤ 40*X^2 := by
    have e : 1+log X ≤ X := by linarith [log_le_sub_one_of_pos xp]
    refine (cut_count h.scale).trans ?_
    exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 40*X)).trans_eq (by ring)
  calc
    _ ≤ 24*X^9 + 16*X^2*(40*X^2+1) := by gcongr
    _ = 24*X^9 + 640*X^4 + 16*X^2 := by ring
    _ ≤ 24*X^9 + 640*X^9 + 16*X^9 := by gcongr <;> first | exact h.scale.le | norm_num
    _ = 680*X^9 := by ring
    _ ≤ X*X^9 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
    _ = _ := by ring

lemma tail_sup (xp : 0 < X) (G B σ x : ℝ) :
    0 ≤ circleR X G B σ x ∧ circleR X G B σ x ≤ 16*X^2 :=
  ⟨circleR_nonneg ..,(min_le_left _ _).trans
    ((pow_le_pow_left₀ (norm_nonneg _) (tail_prime xp x) 2).trans_eq (by ring))⟩

theorem TailScale.local_R (h : TailScale X B)
    (hp : 0 < primeWidth X G) (hu : primeWidth X G ≤ 1) (σ : ℝ)
    (hx : x ∈ shiftDomain) (hy : y ∈ shiftDomain)
    (xy : x ≤ y) (no : ∀ z ∈ Set.Icc x y, z ∉ circleCuts X) :
    |circleR X G B σ x - circleR X G B σ y| ≤ 24*X^9*(y-x) := by
  have v (z : ℝ) : 0 ≤ circleWrap (circleOther X G B σ) z :=
    circlePart_nonneg ..
  exact (tail_clip (norm_nonneg _) (norm_nonneg _) (v x) (v y)
    (tail_prime h.pos x) (tail_prime h.pos y) (h.prime_lip xy)
    (h.c0 hp hu σ hx hy xy no)).trans_eq (by ring)

theorem TailScale.far_R (h : TailScale X B)
    (hp : 0 < primeWidth X G) (hu : primeWidth X G ≤ 1) (σ : ℝ) :
    FarDecay X (circleR X G B σ) := by
  have xp := h.pos
  exact tail_decay (L:=24*X^9) (M:=16*X^2) (circleCuts X) (by positivity) (by positivity)
    (circleR_periodic X G B σ) (circleR_measurable X G B σ) (tail_sup xp G B σ)
    (fun _ hx _ hy xy no => h.local_R hp hu σ hx hy xy no) h.cut_payment

end

section
variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}

variable {θ : ℝ}

/-! ### TailOutcome -/

/-- Far frequencies for the clipped, periodically extended real remainder. -/
theorem circle_tail (gp : 0 ≤ G) (bp : 0 ≤ B) (σ : ℝ) : CircleTail G B σ := by
  filter_upwards [tail_scale_eventually bp,primeWidth_bounds gp] with X h w
  exact h.far_R w.1 w.2.1 σ

/-- 式 (2)。ρ 选择在 θ 与 ν 之间。把差距的四分之一留给 ε，
使中频上的幂次 θ - ρ + 2ε 严格为负。远尾使用同一组 B 和 σ。 -/
theorem minor_unconditional (gp : 0 ≤ G) (th : θ < 1/2) :
    ∃ P₀ : ℝ, 4*G < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → MinorGoal θ G P := by
  obtain ⟨B, ν, σ, P₀, hB, _, _, gap, _, hP₀, reduce⟩ := improvedMinor gp th
  let ρ := (ν + θ) / 2
  let ε := (ρ - θ) / 4
  have hε : 0 < ε := by unfold ε ρ; linarith only [gap]
  have saving : θ - ρ + 2*ε < 0 := by unfold ε ρ; linarith only [gap]
  refine ⟨P₀, hP₀, ?_⟩
  intro P hP
  exact minor_of_decay th hε saving (reduce P hP ε hε) (circle_tail gp hB.le σ)

end

end GoldbachReview
end
