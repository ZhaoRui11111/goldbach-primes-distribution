import G16Decomposition

/-! # 17　大尺度频带

用实际振幅和前三阶导数估计振荡核。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace GoldbachReview

open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory
open Real Filter LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.ExponentialSums (vanDerCorput_integral_second_deriv)

section
variable {η X W F α r D B : ℝ} {j : ℤ} {w a d : ℝ → ℂ}

/-! ### BandPhase -/

def bandWave (j : ℤ) (α x : ℝ) := e (arcPhase j α x)

lemma band_cont (j : ℤ) (α : ℝ) : Continuous (bandWave j α) := by
  unfold bandWave e arcPhase arcShape
  fun_prop

lemma band_curvature (fp : 0 < F) (hp : 0 < η) (hu : η ≤ 1)
    (lo : F*η ≤ 1024*|α|) {x : ℝ} (hx : x ∈ compactRange) :
    F*(η^2*exp (-48)) ≤ |2*π*(32*(32*arcShape α x))| := by
  have u : F*η^2 ≤ 1024*|α| :=
    (mul_le_mul_of_nonneg_left (by nlinarith : η^2 ≤ η) fp.le).trans lo
  have m : exp (-48) ≤ exp (32*(x-2)) := exp_le_exp.mpr (by linarith [hx.1])
  have t := mul_le_mul u m (exp_pos _).le (by positivity)
  rw [arcShape,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<32),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<32),abs_mul,abs_of_pos (exp_pos _)]
  exact (show F*(η^2*exp (-48)) ≤ 32*(32*(|α| *exp (32*(x-2)))) by linarith).trans
    (le_mul_of_one_le_left (by positivity) (by linarith [pi_gt_three]))

def bandFactor := 8 / √(exp (-48))

lemma bandFactor_pos : 0 < bandFactor := by unfold bandFactor; positivity

lemma band_prefix (j : ℤ) (fp : 0 < F) (hp : 0 < η) (hu : η ≤ 1)
    (lo : F*η ≤ 1024*|α|) {b : ℝ} (hb : b ∈ compactRange) :
    ‖∫ x in (1/2:ℝ)..b, bandWave j α x‖ ≤ (bandFactor/η)/√F := by
  have t := vanDerCorput_integral_second_deriv hb.1
    (F:=fun x => 2*π*arcPhase j α x)
    (F':=fun x => 2*π*(-(j:ℝ)+32*arcShape α x))
    (F'':=fun x => 2*π*(32*(32*arcShape α x)))
    (show 0 < F*(η^2*exp (-48)) by positivity)
    (fun x _ => (arcPhase_deriv j α x).const_mul _)
    (fun x _ => (((arcShape_deriv α x).const_mul 32).const_add (-(j:ℝ))).const_mul _)
    (by unfold arcShape; fun_prop)
    (fun _ hx => band_curvature fp hp hu lo ⟨hx.1,hx.2.trans hb.2⟩)
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat] at t
  simp only [bandWave,e]
  refine t.trans_eq ?_
  rw [sqrt_mul fp.le,sqrt_mul (sq_nonneg η),sqrt_sq hp.le,bandFactor]
  ring

/-! ### BandWeight -/

lemma band_weighted (j : ℤ) (fp : 0 < F) (hp : 0 < η) (hu : η ≤ 1)
    (lo : F*η ≤ 1024*|α|) (p : Weight a d) (z : Vanish a)
    (db : ∀ x ∈ compactRange, ‖d x‖ ≤ B) :
    ‖arcOsc a (bandWave j α)‖ ≤ 4*B*(bandFactor/η)/√F := by
  let V (y : ℝ) := ∫ x in (1/2:ℝ)..y, bandWave j α x
  have c := band_cont j α
  have dv : ∀ y ∈ compactRange, HasDerivAt V (bandWave j α y) y := by
    intro y _
    exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have ib := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1/2:ℝ)) (b:=4)
    (u:=a) (u':=d) (v:=V) (v':=bandWave j α)
    (by rw [compact_eq]; exact p.slope) (by rwa [compact_eq])
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) p.cont) (c.intervalIntegrable _ _)
  rw [arcOsc,ib,z.left,z.right,zero_mul,zero_mul,sub_zero,zero_sub,norm_neg]
  have m := (norm_nonneg _).trans (db 4 (by constructor <;> norm_num))
  have rem := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/2:ℝ)) (b:=4)
    (f := fun x => d x * V x) (C:=B*((bandFactor/η)/√F)) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at hx
      have hx' : x ∈ compactRange := ⟨hx.1.le,hx.2⟩
      exact arc_mul_bound (db x hx') (band_prefix j fp hp hu lo hx'))
  refine rem.trans ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<4-1/2)]
  have := bandFactor_pos
  exact (mul_le_mul_of_nonneg_left (by norm_num : (4:ℝ)-1/2 ≤ 4)
    (by positivity : 0 ≤ B*(bandFactor/η/√F))).trans_eq (by ring)

lemma band_rate (xp : 0 < X) (wp : 0 < W) (lw : η*X ≤ 1024*W) (fp : 0 < F) (fr : F ≤ |r|) :
    F*η ≤ 1024*|r*(W/X)| := by
  rw [abs_mul,abs_of_pos (div_pos wp xp)]
  have t := mul_le_mul_of_nonneg_left ((le_div_iff₀ xp).mpr lw) fp.le
  exact t.trans (by
    have := mul_le_mul_of_nonneg_right fr (div_pos wp xp).le
    rw [mul_div_assoc,← mul_assoc,mul_comm F, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by norm_num))

theorem prime_kernel_band :
    ∃ D : ℝ, 0 < D ∧ ∀ {X W η F r : ℝ} {j : ℤ},
      0 < X → 0 < W → η*X ≤ 1024*W → W ≤ 3072*X → 0 < η → η ≤ 1 → 0 < F → F ≤ |r| →
      ‖arcKernel (primeCutoff_smooth η) X W j r‖ ≤ (D/η^3)/√F := by
  obtain ⟨C,cp,h⟩ := prime_arc_two
  have := bandFactor_pos
  refine ⟨4*C*bandFactor,by positivity,?_⟩
  intro X W η F r j xp wp lw wu hp hu fp fr
  obtain ⟨p⟩ := h X W η xp wp wu hp hu
  rw [arcKernel_osc]
  exact (band_weighted j fp hp hu (band_rate xp wp lw fp fr) p.w (arcShift_zero _ _ _)
    (fun x hx => (p.bounds x hx).2.1)).trans_eq (by ring)

/-! ### BandChain -/

lemma band_smooth (h : ContDiff ℝ ∞ a) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n a) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact (contDeriv ih).2.1

lemma band_deriv (h : ContDiff ℝ ∞ a) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n a) (iteratedDeriv (n+1) a x) x := by
  rw [iteratedDeriv_succ]
  exact (contDeriv (band_smooth h n)).1 _

def bandStep (a : ℝ → ℂ) (y : ℝ) := a y * ((32*exp (32*y):ℝ):ℂ)

lemma bandStep_smooth (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (bandStep a) := by
  refine ha.mul (contDiff_iff_contDiffAt.mpr fun x => complex_lift ?_)
  fun_prop

def bandAtom (a : ℝ → ℂ) (m : ℕ) (η α y : ℝ) :=
  a y * iteratedDeriv m (primeCutoff η) (α * exp (32*y))

lemma bandAtom_smooth (ha : ContDiff ℝ ∞ a) (m : ℕ) (η α : ℝ) :
    ContDiff ℝ ∞ (bandAtom a m η α) :=
  ha.mul ((band_smooth (primeCutoff_smooth η) m).comp
    (by fun_prop : ContDiff ℝ ∞ (fun y : ℝ => α * exp (32*y))))

lemma bandAtom_diff (ha : ContDiff ℝ ∞ a) (m : ℕ) (η α : ℝ) :
    deriv (bandAtom a m η α) =
      bandAtom (deriv a) m η α + (fun y => (α:ℂ) * bandAtom (bandStep a) (m+1) η α y) := by
  funext y
  have d := ((hasDerivAt_id' y).const_mul 32).exp.const_mul α
  have g := (band_deriv (primeCutoff_smooth η) m _).scomp y d
  have b := (contDeriv ha).1 y
  have v := (b.mul g).deriv
  simp only [Function.comp_def,Complex.real_smul,Pi.add_apply,bandAtom,bandStep] at v ⊢
  refine v.trans ?_
  push_cast
  ring

lemma bandAtom_rec (ha : ContDiff ℝ ∞ a) (n m : ℕ) (η α y : ℝ) :
    iteratedDeriv (n+1) (bandAtom a m η α) y =
      iteratedDeriv n (bandAtom (deriv a) m η α) y +
      (α:ℂ) * iteratedDeriv n (bandAtom (bandStep a) (m+1) η α) y := by
  have t : ContDiff ℝ n (bandAtom (deriv a) m η α) :=
    (bandAtom_smooth (contDeriv ha).2.1 _ _ _).of_le (by simp)
  have u : ContDiff ℝ n (bandAtom (bandStep a) (m+1) η α) :=
    (bandAtom_smooth (bandStep_smooth ha) _ _ _).of_le (by simp)
  rw [iteratedDeriv_succ',bandAtom_diff ha,iteratedDeriv_add t.contDiffAt
    (contDiff_const.mul u).contDiffAt,iteratedDeriv_const_mul _ u.contDiffAt]

/-! ### BandAmplitude -/

lemma bandAtom_bound (ha : ContDiff ℝ ∞ a) (n m : ℕ) (nm : n+m ≤ 4) :
    ∃ D : ℝ, 0 < D ∧ ∀ {η α y : ℝ}, 0 < η → η ≤ 1 → 0 < α → α ≤ 3072 → |y| ≤ 1 →
    ‖iteratedDeriv n (bandAtom a m η α) y‖ ≤ D/η^4 := by
  induction n generalizing a m with
  | zero =>
    obtain ⟨C,cp,h⟩ := primeCutoff_derivatives m
    obtain ⟨B,b⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
      ha.continuous.continuousOn
    have v : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨max B 1*C,by positivity,?_⟩
    intro η α y hp hu _ _ hy
    rw [iteratedDeriv_zero,bandAtom,mul_div_assoc]
    refine arc_mul_bound ((b y (_root_.abs_le.mp hy)).trans (le_max_left _ _)) ((h η hp _).trans ?_)
    exact div_le_div_of_nonneg_left cp.le (by positivity)
      (pow_le_pow_of_le_one hp.le hu (by omega))
  | succ n ih =>
    obtain ⟨C,cp,h⟩ := ih (contDeriv ha).2.1 m (by omega)
    obtain ⟨B,bp,b⟩ := ih (bandStep_smooth ha) (m+1) (by omega)
    refine ⟨C+3072*B,by positivity,?_⟩
    intro η α y hp hu ap au hy
    rw [bandAtom_rec ha,add_div,mul_div_assoc]
    refine (norm_add_le ..).trans
      (add_le_add (h hp hu ap au hy) (arc_mul_bound ?_ (b hp hu ap au hy)))
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap]

lemma band_off (w : ℝ → ℂ) (X W : ℝ) (n : ℕ) {y : ℝ} (hy : 1/2 < |y|) :
    iteratedDeriv n (logTest w X W) y = 0 := by
  have h : logTest w X W =ᶠ[nhds y] (fun _ => 0) := by
    filter_upwards [(isOpen_lt (continuous_const (y:=(1/2:ℝ)))
      (show Continuous (fun u : ℝ => |u|) by fun_prop)).mem_nhds hy] with u hu
    exact logTest_support w X W (le_of_lt hu)
  have t : iteratedDeriv n (fun _ : ℝ => (0:ℂ)) = fun _ => 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ,ih]; ext; simp
  rw [h.iteratedDeriv_eq n,t]

theorem band_log_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ {X W η : ℝ}, 0 < X → 0 < W → W ≤ 3072*X → 0 < η → η ≤ 1 →
    ∀ {n : ℕ}, n ≤ 4 → ∀ y, ‖iteratedDeriv n (logTest (primeCutoff η) X W) y‖ ≤ D/η^4 := by
  let v := fun y : ℝ => (logWindow y:ℂ)
  have vs : ContDiff ℝ ∞ v :=
    contDiff_iff_contDiffAt.mpr fun _ => complex_lift logWindow_smooth.contDiffAt
  have all (n : ℕ) := bandAtom_bound vs (min n 4) 0 (by omega)
  choose C cp h using all
  have p : 0 < ∑ i ∈ range 5, C i := sum_pos (fun i _ => cp i) (by simp)
  refine ⟨_,p,?_⟩
  intro X W η xp wp wu hp hu n hn y
  by_cases hy : |y| ≤ 1
  · have eq : logTest (primeCutoff η) X W = bandAtom v 0 η (W/X) := by
      funext x
      simp [logTest,bandAtom,v,div_mul_eq_mul_div]
    rw [eq]
    have t := h n hp hu (div_pos wp xp) ((div_le_iff₀ xp).mpr wu) hy
    rw [min_eq_left hn] at t
    exact t.trans (div_le_div_of_nonneg_right (single_le_sum (f:=C)
      (fun i _ => (cp i).le) (mem_range.mpr (by omega))) (by positivity))
  · rw [band_off _ _ _ _ (by linarith),norm_zero]
    positivity

/-! ### BandIntegral -/

def bandShift (a : ℝ → ℂ) (n : ℕ) (u x : ℝ) := iteratedDeriv n a (x-2+u)

def bandIntegral (a v : ℝ → ℂ) (n : ℕ) (u : ℝ) := arcOsc (bandShift a n u) v

lemma band_integral_deriv (ha : ContDiff ℝ ∞ a) (n : ℕ)
    (db : ∀ y, ‖iteratedDeriv (n+1) a y‖ ≤ D) (u : ℝ) (j : ℤ) (α : ℝ) :
    HasDerivAt (bandIntegral a (bandWave j α) n)
      (bandIntegral a (bandWave j α) (n+1) u) u := by
  let g := fun (m : ℕ) (t x : ℝ) => bandShift a m t x * bandWave j α x
  let μ := volume.restrict (Set.Ioc (1/2:ℝ) 4)
  have c (m : ℕ) (t : ℝ) : Continuous (g m t) :=
    ((band_smooth ha m).continuous.comp (show Continuous (fun x : ℝ => x-2+t)
      by fun_prop)).mul (band_cont j α)
  have b : Integrable (fun _ => D) μ := by
    exact integrableOn_const (measure_Ioc_lt_top.ne)
  have r := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=g n) (F':=g (n+1)) (x₀:=u) (s:=Set.univ) univ_mem
    (Eventually.of_forall fun t => (c n t).aestronglyMeasurable)
    ((c n u).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (c (n+1) u).aestronglyMeasurable (Eventually.of_forall fun x t _ => by
      unfold g
      rw [norm_mul,bandWave,norm_e,mul_one]
      exact db _)
    b (Eventually.of_forall fun x t _ => by
      have h := (band_deriv ha n _).scomp t ((hasDerivAt_id' t).const_add (x-2))
      rw [one_smul] at h
      exact h.mul_const _)
  have e (m : ℕ) : bandIntegral a (bandWave j α) m = fun t => ∫ x, g m t x ∂μ := by
    funext t
    exact intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 4)
  rw [e,e]
  exact r.2

lemma band_shift_weight (ha : ContDiff ℝ ∞ a) (n : ℕ) (u : ℝ) :
    Weight (bandShift a n u) (bandShift a (n+1) u) := by
  refine ⟨?_,((band_smooth ha (n+1)).continuous.comp
    (show Continuous (fun x : ℝ => x-2+u) by fun_prop)).continuousOn⟩
  intro x _
  have h := (band_deriv ha n _).scomp x (((hasDerivAt_id' x).sub_const 2).add_const u)
  rw [one_smul] at h
  exact h

/-! ### BandSlider -/

def bandSlide (t : ℝ) := -log t/32
def bandVelocity (t : ℝ) := (-1/32:ℝ)*t⁻¹
def bandSpeed (t : ℝ) := (bandVelocity t:ℂ)

lemma band_slide_small {t : ℝ} (ht : t ∈ compactRange) : |bandSlide t| ≤ 1/2 := by
  have h := log_le_sub_one_of_pos (range_pos ht)
  have g := log_le_sub_one_of_pos (inv_pos.mpr (range_pos ht))
  rw [log_inv] at g
  have v : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ (range_pos ht) (by norm_num)]; linarith [ht.1]
  unfold bandSlide
  exact _root_.abs_le.mpr ⟨by linarith [ht.2],by linarith⟩

lemma band_slide_deriv {t : ℝ} (ht : t ∈ compactRange) :
    HasDerivAt bandSlide (bandVelocity t) t := by
  have h := (Real.hasDerivAt_log (range_pos ht).ne').neg.div_const 32
  unfold bandSlide bandVelocity
  convert h using 1
  ring

lemma band_speed_facts :
    ∃ v₁ v₂ : ℝ → ℂ, Weight bandSpeed v₁ ∧ Weight v₁ v₂ ∧
    ∀ t ∈ compactRange, ‖bandSpeed t‖ ≤ 1 ∧ ‖v₁ t‖ ≤ 1 ∧ ‖v₂ t‖ ≤ 1 := by
  let v₁ := fun t : ℝ => ((1/32*t⁻¹^2:ℝ):ℂ)
  let v₂ := fun t : ℝ => ((-1/16*t⁻¹^3:ℝ):ℂ)
  refine ⟨v₁,v₂,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro t ht
    have h := (hasDerivAt_inv (range_pos ht).ne').const_mul (-1/32)
    unfold bandSpeed bandVelocity v₁
    convert h.ofReal_comp using 1
    push_cast
    ring
  · have hp : ∀ t ∈ compactRange, t ≠ 0 := fun _ ht => (range_pos ht).ne'
    unfold v₁
    fun_prop (disch:=exact hp)
  · intro t ht
    have h := ((hasDerivAt_inv (range_pos ht).ne').pow 2).const_mul (1/32)
    unfold v₁ v₂
    convert h.ofReal_comp using 1
    push_cast
    ring
  · have hp : ∀ t ∈ compactRange, t ≠ 0 := fun _ ht => (range_pos ht).ne'
    unfold v₂
    fun_prop (disch:=exact hp)
  · intro t ht
    have p := inv_pos.mpr (range_pos ht)
    have v : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ (range_pos ht) (by norm_num)]; linarith [ht.1]
    simp only [bandSpeed,bandVelocity,v₁,v₂,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos p,abs_of_pos (by positivity : 0 < t⁻¹^2),abs_of_pos (by positivity : 0 < t⁻¹^3)]
    norm_num
    constructor
    · linarith
    constructor
    · rw [← inv_pow]; linarith [pow_le_pow_left₀ p.le v 2]
    · rw [← inv_pow]; linarith [pow_le_pow_left₀ p.le v 3]

/-! ### BandMoments -/

def bandMoment (a : ℝ → ℂ) (j : ℤ) (α : ℝ) (n : ℕ) (t : ℝ) :=
  bandIntegral a (bandWave j α) n (bandSlide t)

lemma band_moment_diff (ha : ContDiff ℝ ∞ a)
    (db : ∀ {n : ℕ}, n ≤ 4 → ∀ y, ‖iteratedDeriv n a y‖ ≤ D)
    (j : ℤ) (α : ℝ) {n : ℕ} (hn : n ≤ 3) {t : ℝ} (ht : t ∈ compactRange) :
    HasDerivAt (bandMoment a j α n) (bandSpeed t * bandMoment a j α (n+1) t) t := by
  have h := (band_integral_deriv ha n (db (n:=n+1) (by omega)) _ j α).scomp t (band_slide_deriv ht)
  rw [Complex.real_smul] at h
  exact h

lemma band_moment_weight (ha : ContDiff ℝ ∞ a)
    (db : ∀ {n : ℕ}, n ≤ 4 → ∀ y, ‖iteratedDeriv n a y‖ ≤ D)
    (j : ℤ) (α : ℝ) {n : ℕ} (hn : n ≤ 2) :
    Weight (bandMoment a j α n) (fun t => bandSpeed t * bandMoment a j α (n+1) t) := by
  obtain ⟨_,_,w₀,_⟩ := band_speed_facts
  exact ⟨fun _ ht => band_moment_diff ha db j α (by omega) ht,
    w₀.continuous.mul (fun _ ht =>
      (band_moment_diff ha db j α (n:=n+1) (by omega) ht).continuousAt.continuousWithinAt)⟩

lemma band_moment_bound (hw : ContDiff ℝ ∞ w)
    (db : ∀ {n : ℕ}, n ≤ 4 → ∀ y, ‖iteratedDeriv n (logTest w X W) y‖ ≤ D)
    (j : ℤ) (fp : 0 < F) (hp : 0 < η) (hu : η ≤ 1)
    (lo : F*η ≤ 1024*|α|) {n : ℕ} (hn : n ≤ 3) {t : ℝ} (ht : t ∈ compactRange) :
    ‖bandMoment (logTest w X W) j α n t‖ ≤ 4*D*(bandFactor/η)/√F := by
  have u := _root_.abs_le.mp (band_slide_small ht)
  refine band_weighted j fp hp hu lo (band_shift_weight (logTest_smooth hw X W) n _) ?_
    (fun _ _ => db (n:=n+1) (by omega) _)
  constructor
  · exact band_off w X W n (lt_of_lt_of_le (by linarith : 1/2 < -((1/2:ℝ)-2+bandSlide t))
      (neg_le_abs _))
  · exact band_off w X W n (lt_of_lt_of_le (by linarith : 1/2 < 4-2+bandSlide t) (le_abs_self _))

/-! ### BandTriple -/

structure BandTriple (a : ℝ → ℂ) (D : ℝ) where
  d : ℝ → ℂ
  b : ℝ → ℂ
  c : ℝ → ℂ
  w : Weight a d
  w₁ : Weight d b
  w₂ : Weight b c
  bounds : ∀ x ∈ compactRange, ‖a x‖ ≤ D ∧ ‖d x‖ ≤ D ∧ ‖b x‖ ≤ D ∧ ‖c x‖ ≤ D

lemma band_one_mul {a b : ℂ} (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ D) : ‖a*b‖ ≤ D :=
  (arc_mul_bound u v).trans_eq (one_mul _)

lemma band_triple {M : ℕ → ℝ → ℂ}
    (p : ∀ {n : ℕ}, n ≤ 2 → Weight (M n) (fun t => bandSpeed t * M (n+1) t))
    (b : ∀ {n : ℕ}, n ≤ 3 → ∀ t ∈ compactRange, ‖M n t‖ ≤ D) :
    Nonempty (BandTriple (M 0) (8*D)) := by
  obtain ⟨_,_,v,w,r⟩ := band_speed_facts
  have t₀ := p (n:=0) (by decide)
  have t₁ := p (n:=1) (by decide)
  have t₂ := p (n:=2) (by decide)
  have h₁ := v.arcMul t₁
  have h₂ := (w.arcMul t₁).arcAdd (v.arcMul (v.arcMul t₂))
  refine ⟨⟨_,_,_,t₀,h₁,h₂,?_⟩⟩
  intro t ht
  obtain ⟨x,y,z⟩ := r t ht
  have b₀ := b (n:=0) (by decide) t ht
  have b₁ := b (n:=1) (by decide) t ht
  have b₂ := b (n:=2) (by decide) t ht
  have b₃ := b (n:=3) (by decide) t ht
  have dp := (norm_nonneg _).trans b₀
  refine ⟨b₀.trans (by linarith only [dp]),(band_one_mul x b₁).trans (by linarith only [dp]),
    (arc_add_bound (band_one_mul y b₁) (band_one_mul x (band_one_mul x b₂))).trans
      (by linarith only [dp]),?_⟩
  have a := arc_add_bound (band_one_mul z b₁) (band_one_mul y (band_one_mul x b₂))
  have c := band_one_mul x (arc_add_bound (band_one_mul y b₂) (band_one_mul x (band_one_mul x b₃)))
  have e := arc_add_bound ((band_one_mul y (band_one_mul x b₂)).trans
    (by linarith only [dp] : D ≤ 2*D)) c
  exact (norm_add_le ..).trans ((add_le_add a e).trans (by linarith only [dp]))

variable {u v : ℝ → ℂ} {A : ℝ}

def Smooth3.bandMul (p : Smooth3 u A) (r : BandTriple v B) :
    Smooth3 (fun t => u t * v t) (8*A*B) := by
  have w := p.w.arcMul r.w
  have w₁ := (p.w₁.arcMul r.w).arcAdd (p.w.arcMul r.w₁)
  have w₂ := ((p.w₂.arcMul r.w).arcAdd (p.w₁.arcMul r.w₁)).arcAdd
    ((p.w₁.arcMul r.w₁).arcAdd (p.w.arcMul r.w₂))
  refine ⟨_,_,_,w,w₁,w₂,⟨by simp only [p.z.left,zero_mul],by simp [p.z.right]⟩,
    ⟨by simp only [p.z₁.left,p.z.left,zero_mul,zero_add],by simp [p.z₁.right,p.z.right]⟩,?_⟩
  intro t ht
  obtain ⟨a₀,a₁,a₂,a₃⟩ := p.bounds t ht
  obtain ⟨b₀,b₁,b₂,b₃⟩ := r.bounds t ht
  have m := mul_nonneg ((norm_nonneg _).trans a₀) ((norm_nonneg _).trans b₀)
  exact ⟨(arc_mul_bound a₀ b₀).trans (by linarith only [m]),
    (arc_add_bound (arc_mul_bound a₁ b₀) (arc_mul_bound a₀ b₁)).trans (by linarith only [m]),
    (arc_add_bound (arc_add_bound (arc_mul_bound a₂ b₀) (arc_mul_bound a₁ b₁))
      (arc_add_bound (arc_mul_bound a₁ b₁) (arc_mul_bound a₀ b₂))).trans (by linarith only [m]),
    (arc_add_bound
      (arc_add_bound (arc_add_bound (arc_mul_bound a₃ b₀) (arc_mul_bound a₂ b₁))
        (arc_add_bound (arc_mul_bound a₂ b₁) (arc_mul_bound a₁ b₂)))
      (arc_add_bound (arc_add_bound (arc_mul_bound a₂ b₁) (arc_mul_bound a₁ b₂))
        (arc_add_bound (arc_mul_bound a₁ b₂) (arc_mul_bound a₀ b₃)))).trans_eq (by ring)⟩

end

section
variable {η X W F α r D B : ℝ} {j : ℤ} {w a d : ℝ → ℂ}

/-! ### BandWindow -/

def bandWindow (t : ℝ) := primeCutoff (1/6) ((2*t-1)/3)

lemma bandWindow_one (t : ℝ) (ht : t ∈ Set.Icc (1:ℝ) 2) : bandWindow t = 1 :=
  primeCutoff_one (by norm_num) (by linarith [ht.1]) (by linarith [ht.2])

lemma bandWindow_support {t : ℝ} (ht : bandWindow t ≠ 0) : 3/4 < t ∧ t < 7/2 := by
  obtain ⟨a,b⟩ := primeCutoff_support (show (0:ℝ) < 1/6 by norm_num) (by norm_num) ht
  constructor <;> linarith

lemma bandWindow_smooth : ∃ C : ℝ, 0 < C ∧ Nonempty (Smooth3 bandWindow C) := by
  have h : ContDiff ℝ ∞ bandWindow :=
    (primeCutoff_smooth _).comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => (2*t-1)/3))
  have z (t : ℝ) (ht : t < 3/4 ∨ 7/2 < t) :
      bandWindow t = 0 ∧ deriv bandWindow t = 0 := by
    have g : bandWindow =ᶠ[nhds t] fun _ => 0 := by
      rcases ht with ht|ht
      · filter_upwards [gt_mem_nhds ht] with y hy
        exact Classical.byContradiction fun m => (bandWindow_support m).1.not_ge hy.le
      · filter_upwards [lt_mem_nhds ht] with y hy
        exact Classical.byContradiction fun m => (bandWindow_support m).2.not_ge hy.le
    exact ⟨g.eq_of_nhds,((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq g).deriv⟩
  have l := z (1/2) (by norm_num)
  have r := z 4 (by norm_num)
  obtain ⟨p,q,d,b⟩ := contDeriv h
  obtain ⟨p₁,q₁,d₁,b₁⟩ := contDeriv q
  obtain ⟨p₂,q₂,d₂,b₂⟩ := contDeriv q₁
  obtain ⟨_,_,d₃,b₃⟩ := contDeriv q₂
  refine ⟨max 1 (max d (max d₁ (max d₂ d₃))),lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    ⟨⟨_,_,_,⟨fun x _ => p x,q.continuous.continuousOn⟩,⟨fun x _ => p₁ x,
      q₁.continuous.continuousOn⟩,⟨fun x _ => p₂ x,q₂.continuous.continuousOn⟩,
      ⟨l.1,r.1⟩,⟨l.2,r.2⟩,?_⟩⟩⟩
  intro x hx
  have a : x ∈ wideRange := ⟨by linarith [hx.1],hx.2⟩
  exact ⟨(b x a).trans (by simp),(b₁ x a).trans (by simp),(b₂ x a).trans (by simp),
    (b₃ x a).trans (by simp)⟩

/-! ### BandProfile -/

lemma band_profile_eq (w : ℝ → ℂ) (X W r : ℝ) (j : ℤ) :
    arcProfile w bandWindow X W r j =
      fun t => bandWindow t * bandMoment (logTest w X W) j (r*(W/X)) 0 t := by
  funext t
  by_cases h : bandWindow t = 0
  · simp [arcProfile,h]
  have u := bandWindow_support h
  have d := _root_.abs_le.mp (band_slide_small (t:=t)
    ⟨by linarith [u.1],by linarith [u.2]⟩)
  rw [arcProfile,← integral_sub_right_eq_self _ (2:ℝ),bandMoment,bandIntegral,arcOsc,
    intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 4),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine congrArg (fun z : ℂ => bandWindow t * z) ?_
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [bandShift,iteratedDeriv_zero,bandWave,arcPhase,arcShape,e_add,Int.cast_neg,mul_assoc,
      bandSlide,neg_div,sub_eq_add_neg]
  · intro x hx
    rw [bandShift,iteratedDeriv_zero,logTest_support,zero_mul]
    rw [Set.mem_Ioc] at hx
    by_contra! h
    have z := _root_.abs_lt.mp h
    exact hx ⟨by linarith,by linarith⟩

theorem prime_band_profile :
    ∃ D : ℝ, 0 < D ∧ ∀ {X W η F r : ℝ} {j : ℤ},
      0 < X → 0 < W → η*X ≤ 1024*W → W ≤ 3072*X → 0 < η → η ≤ 1 → 0 < F → F ≤ |r| →
      Nonempty (Smooth3 (arcProfile (primeCutoff η) bandWindow X W r j) ((D/η^5)/√F)) := by
  obtain ⟨C,cp,⟨p⟩⟩ := bandWindow_smooth
  obtain ⟨E,ep,t⟩ := band_log_bound
  have := bandFactor_pos
  refine ⟨8*C*(8*(4*E*bandFactor)),by positivity,?_⟩
  intro X W η F r j xp wp lw wu hp hu fp fr
  have z := @t X W η xp wp wu hp hu
  have m := band_triple
    (M:=bandMoment (logTest (primeCutoff η) X W) j (r*(W/X)))
    (fun h => band_moment_weight (logTest_smooth (primeCutoff_smooth _) _ _) (@z) _ _ h)
    (fun h _ ht => band_moment_bound (primeCutoff_smooth _) z j fp hp hu (band_rate xp wp lw fp fr) h ht)
  rw [band_profile_eq,show (8*C*(8*(4*E*bandFactor))/η^5)/√F =
    8*C*(8*(4*(E/η^4)*(bandFactor/η)/√F)) by ring]
  exact ⟨p.bandMul m.some⟩

/-! ### BandActual -/

/-- Both signs at each active scale use the same constant and actual smoothing width. -/
theorem actual_large_band :
    ∃ D : ℝ, 0 < D ∧ ∀ {X G F B δ θ ν σ A C : ℝ},
    GaussReduction X G B δ θ ν σ A C →
      1 ≤ F → F ≤ X^(1/2:ℝ) → ∀ y : ℝ, F ≤ |y| →
      ∀ r : ℕ, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X (primeWidth X G),
        F * arcRestTotal (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
          X F B σ (fun j t => arcKernel (primeCutoff_smooth (primeWidth X G)) X
            (volumeScale (slots r) (extendIndex u)) j (y*t))
          (volume.restrict (Set.Icc (1:ℝ) 2)) ≤
        arcLoss X (arcMellinCost (D / primeWidth X G ^ 5)) *
          (log X ^ C * X^(-(ν+θ)/2)) := by
  obtain ⟨D,dp,p⟩ := prime_band_profile
  refine ⟨D,dp,?_⟩
  intro X G F B δ θ ν σ A C h fp fu y fy r hr u m
  have b := h.boxes fp fu (primeWidth X G) hr u m
  have w := (mem_filter.mp m).2
  exact b.arc_signed h.scale fp (primeCutoff_smooth _) y bandWindow_one
    (fun j => (p (j:=j) (zero_lt_one.trans h.scale)
      (zero_lt_one.trans_le (volume_one _ _)) w.1 w.2 h.width.1 h.width.2
      (zero_lt_one.trans_le fp) fy).some)

end

end GoldbachReview
end
