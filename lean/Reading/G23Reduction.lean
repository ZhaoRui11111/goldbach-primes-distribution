import G18Remainder
import G22Translations

/-! # 23　两次替换

在同一组参数下合并式 (21)、(23)、(24)，保留原始素数列。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace GoldbachReview

open Finset
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open MeasureTheory
open Filter

section
variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}

/-! ### ShiftBasis -/

def unitSource (z u : SourcePoint) : ℂ := if u = z then 1 else 0

lemma basis_tile (hw : ContDiff ℝ ∞ w) (xp : 1 ≤ X) (W : ℝ)
    (m : z ∈ fullWindow X (2^i) B) {q a : ℕ} [NeZero q]
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hq : (q,a) ∈ arcList X) (h : x ∈ scaleTile X (q,a) i) :
    arcOperator hw X W B i (unitSource z) x =
    if z.1.1 ∣ q then arcFactor q a z.1 * arcKernel hw X W z.2 (arcOffsetX X (q,a) x)
    else 0 := by
  have up : (q:ℝ)*2^i ≤ X^(1/2:ℝ) := by rw [← sqrt_eq_rpow]; exact tile_size hq h
  rw [on_tile _ xp _ _ _ _ ⟨hx.1.le,hx.2⟩ hq h,
    branch_eq_window _ _ _ _ _ _ (one_le_pow₀ (by norm_num)) up,arcWindow,sum_filter]
  rw [sum_eq_single_of_mem z m]
  · simp [unitSource]
  · intro u _ ne
    simp [unitSource,ne]

lemma basis_off (hw : ContDiff ℝ ∞ w) (W B : ℝ) (i : ℕ) (b : SourcePoint → ℂ)
    (h : ¬ ∃ p ∈ arcList X, x ∈ scaleTile X p i) :
    arcOperator hw X W B i b x = 0 := by
  exact sum_eq_zero fun p hp => Set.indicator_of_notMem (fun m => h ⟨p,hp,m⟩) _

lemma basis_sum (hw : ContDiff ℝ ∞ w) (xp : 1 ≤ X) (W : ℝ)
    (S : Finset SourcePoint) (hs : S ⊆ fullWindow X (2^i) B) (b : SourcePoint → ℂ)
    (hx : x ∈ shiftDomain) :
    (∑ z ∈ S, b z * arcOperator hw X W B i (unitSource z) x) =
    arcOperator hw X W B i (fun z => if z ∈ S then b z else 0) x := by
  by_cases h : ∃ p ∈ arcList X, x ∈ scaleTile X p i
  · obtain ⟨⟨q,a⟩,hq,tile⟩ := h
    have qp : 0 < q := (arcList_iff.mp hq).1.1
    let inst : NeZero q := ⟨qp.ne'⟩
    have up : (q:ℝ)*2^i ≤ X^(1/2:ℝ) := by rw [← sqrt_eq_rpow]; exact tile_size hq tile
    rw [on_tile _ xp _ _ _ _ ⟨hx.1.le,hx.2⟩ hq tile,
      branch_eq_window _ _ _ _ _ _ (one_le_pow₀ (by norm_num)) up,arcWindow,sum_filter]
    refine Eq.trans ?_ (sum_subset hs ?_)
    · refine sum_congr rfl fun z hz => ?_
      rw [basis_tile hw xp W (hs hz) hx hq tile,ite_eq_left hz]
      split <;> ring
    · intro z _ no
      simp [no]
  · simp only [fun b => basis_off hw W B i b h,mul_zero,sum_const_zero]

/-! ### ShiftFactor -/

open LixiangAnalyticNumberTheory.AdditiveNumberTheory

def basisCost (X D η : ℝ) := (6*(1+log X))^2 * coordinateCost D η

lemma basisCost_nn (X D η : ℝ) : 0 ≤ basisCost X D η := by
  unfold basisCost coordinateCost
  positivity

def decayAt (X W η D : ℝ) : Prop := ∀ (j : ℤ) (r : ℝ),
  ‖arcKernel (primeCutoff_smooth η) X W j r‖^2 ≤ coordinateCost D η / (1+|r|)

lemma shift_factor (d : decayAt X W η D)
    {q a : ℕ} [NeZero q] (qu : (q:ℝ) ≤ X) (hz : z.1 ∈ arcSources q) (ξ : ℝ) :
    ‖arcFactor q a z.1 * arcKernel (primeCutoff_smooth η) X W z.2 ξ‖^2 ≤
      basisCost X D η * ((z.1.1:ℝ)/q) * ((q:ℝ)*(1+|ξ|))⁻¹ := by
  have qp := NeZero.pos q
  have ql : 0 < (q:ℝ) := by positivity
  have r := (div_totient_le_six_mul_log qp).trans
    (show 6*(1+log q) ≤ 6*(1+log X) by linarith [log_le_log ql qu])
  have cc : 0 ≤ coordinateCost D η := by unfold coordinateCost; positivity
  have m := pow_le_pow_left₀ (norm_nonneg _) (arcFactor_bound hz a) 2
  rw [div_pow,sq_sqrt (by positivity)] at m
  rw [norm_mul,mul_pow]
  refine (mul_le_mul m (d z.2 ξ) (sq_nonneg _) (by positivity)).trans ?_
  have qt : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr qp
  calc
    _ = ((q:ℝ)/q.totient)^2 * coordinateCost D η * ((z.1.1:ℝ)/q) *
        ((q:ℝ)*(1+|ξ|))⁻¹ := by field_simp
    _ ≤ _ := by
      unfold basisCost
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r 2) cc)
          (by positivity)) (by positivity)

lemma shift_offset (X x t s : ℝ) (p : ℕ × ℕ) {q : ℕ} [NeZero q] (a : ℕ) :
    ∃ n : ℤ, arcOffsetX X (q,a) (periodPoint (x + -turn t s p)) =
      X * ((x + -s*t) - ((n:ℝ)/q - (-s)*((p.2:ℝ)/p.1))) := by
  refine ⟨(a:ℤ) - (1-⌈x + -turn t s p⌉)*q,?_⟩
  unfold arcOffsetX periodPoint turn
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_one]
  have qp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [sub_div,mul_div_cancel_right₀ _ qp.ne']
  ring

end

section
variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}

variable {R : ℝ → ℝ}

/-! ### ShiftReplace -/

lemma replacement_scalar {a b c d r u : ℝ} (bp : 0 ≤ b) (cp : 0 ≤ c)
    (dp : 0 ≤ d) (rp : 0 ≤ r) (ra : r ≤ a)
    (la : a ≤ 3*(c+r)) (lb : b ≤ 3*(d+u)) :
    a*b ≤ 9*(c*b+a*d+r*u) := by
  nlinarith only [mul_le_mul_of_nonneg_right la bp,mul_le_mul_of_nonneg_left lb rp,
    mul_le_mul_of_nonneg_right ra dp,mul_nonneg cp bp]

lemma shift_compare (xp : 0 ≤ X) (θ T t : ℝ)
    (ui : IntegrableOn U shiftDomain) (per : Function.Periodic U 1)
    (un : ∀ x, 0 ≤ U x) (rm : Measurable R) (rn : ∀ x, 0 ≤ R x)
    (rc : ∀ x, R x ≤ primeSquare X x)
    (b : ∀ x, primeSquare X x ≤ 3*(U x+R x)) :
    minorForm X θ T t (primeSquare X) (primeSquare X) ≤
      9*(minorForm X θ T t U (primeSquare X) + minorForm X θ T t (primeSquare X) U +
        minorForm X θ T t R R) := by
  unfold minorForm
  rw [← mul_add,← mul_add,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ xp
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_add,← mul_add,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold tau; positivity)
  let y := fun x : ℝ => x+(a:ℝ)/d+t
  let K := shiftDomain ∩ minorSet X T d
  have cont : Continuous y := by unfold y; fun_prop
  have sub : K ⊆ Set.Icc (0:ℝ) 1 := Set.inter_subset_left.trans Set.Ioc_subset_Icc_self
  have ui' : IntegrableOn U (Set.Icc (0:ℝ) 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr ui
  have m : IntegrableOn (fun x => U (y x)) (Set.Icc (0:ℝ) 1) := by
    apply (integrableOn_Icc_iff_integrableOn_Ioc).mpr
    simpa only [y,add_assoc] using shift_int per ui ((a:ℝ)/d+t)
  have li : IntegrableOn (fun x => U x * primeSquare X (y x)) K :=
    (ui'.mul_continuousOn ((primeSquare_cont X).comp cont).continuousOn isCompact_Icc).mono_set sub
  have ri : IntegrableOn (fun x => primeSquare X x * U (y x)) K :=
    (m.continuousOn_mul (primeSquare_cont X).continuousOn isCompact_Icc).mono_set sub
  have pi' := minor_integrable X T t d a
  have ci : IntegrableOn (fun x => R x * R (y x)) K := by
    refine Integrable.mono' pi' (rm.mul (rm.comp cont.measurable)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (rn x) (rn (y x)))]
    exact mul_le_mul (rc _) (rc _) (rn _) (sq_nonneg _)
  have lr : IntegrableOn (fun x => U x * primeSquare X (y x) + primeSquare X x * U (y x)) K :=
    li.add ri
  change _ ≤ 9 * ((∫ x in K, U x * primeSquare X (y x)) +
    (∫ x in K, primeSquare X x * U (y x)) + (∫ x in K, R x * R (y x)))
  rw [← integral_add li ri,← integral_add lr ci,← integral_const_mul]
  exact integral_mono pi' ((lr.add ci).const_mul 9)
    (fun x => replacement_scalar (sq_nonneg _) (un x) (un (y x)) (rn x)
      (rc x) (b x) (b (y x)))

end

section
variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}

/-! ### ShiftSample -/

def basisSquare (X W η B : ℝ) (i : ℕ) (z : SourcePoint) (x : ℝ) :=
  ‖arcOperator (primeCutoff_smooth η) X W B i (unitSource z) x‖^2

lemma basis_sample (xp : 1 < X) (decay : decayAt X W η D)
    (m : z ∈ fullWindow X (2^i) B) (x t s : ℝ) (p : ℕ × ℕ)
    (nz : circleWrap (basisSquare X W η B i z) (x + -turn t s p) ≠ 0) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ X ∧ z.1.1 ∣ q ∧ ∃ a : ℤ,
      circleWrap (basisSquare X W η B i z) (x + -turn t s p) ≤
        basisCost X D η * ((z.1.1:ℝ)/q) *
        ((q:ℝ)*(1+X*|x + -s*t - ((a:ℝ)/q-(-s)*((p.2:ℝ)/p.1))|))⁻¹ := by
  let y := periodPoint (x + -turn t s p)
  have h : ∃ u ∈ arcList X, y ∈ scaleTile X u i := by
    by_contra no
    apply nz
    change basisSquare X W η B i z y = 0
    rw [basisSquare,basis_off _ _ _ _ _ no,norm_zero,zero_pow (by decide)]
  obtain ⟨⟨q,a⟩,hq,g⟩ := h
  have qp : 0 < q := (arcList_iff.mp hq).1.1
  let inst : NeZero q := ⟨qp.ne'⟩
  have qu : (q:ℝ) ≤ X := (arcList_iff.mp hq).1.2.trans
    (by rw [sqrt_eq_rpow]; exact rpow_le_self_of_one_le xp.le (by norm_num))
  have e := basis_tile (primeCutoff_smooth η) xp.le W m (periodPoint_mem _) hq g
  have dvd : z.1.1 ∣ q := by
    by_contra no
    apply nz
    rw [circleWrap,basisSquare,e,ite_eq_right no,norm_zero,zero_pow (by decide)]
  obtain ⟨n,en⟩ := shift_offset X x t s p (q:=q) a
  refine ⟨q,qp,qu,dvd,n,?_⟩
  rw [circleWrap,basisSquare,e,ite_eq_left dvd]
  have b := shift_factor (a:=a) (z:=z) decay qu
    (arcSources_mem.mpr ⟨dvd,(conductor_mem.mp m).2.1⟩) (arcOffsetX X (q,a) y)
  refine b.trans_eq ?_
  unfold y
  rw [en,abs_mul,abs_of_pos (zero_lt_one.trans xp)]

theorem basis_probes (xp : 1 < X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (tp : 0 < T) (u : |t| ≤ T/(2*X)) (decay : decayAt X W η D)
    (m : z ∈ fullWindow X (2^i) B) (x : ℝ) :
    (∑ p ∈ shifts X θ, shiftProbe X T t s (circleWrap (basisSquare X W η B i z)) p x) ≤
      basisCost X D η * ((1+log X)*gridCost X T (X^θ)) := by
  let H := fun p => circleWrap (basisSquare X W η B i z) (x + -turn t s p)
  let S := (shifts X θ).filter (fun p => x + -turn t s p ∈ shiftGate X T t s p ∧ H p ≠ 0)
  have e : (∑ p ∈ shifts X θ, shiftProbe X T t s (circleWrap (basisSquare X W η B i z)) p x) =
      ∑ p ∈ S, (tau p.1)⁻¹ * H p := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    change (if x + -turn t s p ∈ shiftGate X T t s p then (tau p.1)⁻¹ * H p else 0) = _
    by_cases h : H p = 0 <;> simp [h]
  have pos := zero_lt_one.trans xp
  have q : (X^θ)^2 ≤ X := by
    rw [← rpow_mul_natCast pos.le]
    exact rpow_le_self_of_one_le xp.le (by push_cast; linarith)
  rw [e]
  refine grid_shift_image (x:=x + -s*t) (σ:= -s) xp.le tp (by positivity) q
    (conductor_mem.mp m).1.1 (by rcases ss with rfl|rfl <;> norm_num) S H
    (basisCost_nn ..) ?_
  intro p hp
  obtain ⟨h,a,b⟩ := mem_filter.mp hp
  obtain ⟨d,k,c⟩ := shifts_mem.mp h
  obtain ⟨lo,hi⟩ := mem_Icc.mp d
  exact ⟨lo,(Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity)),k,c,
    shift_probe_gate ss u lo a,basis_sample xp decay m x t s p b⟩

end

section
variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}

/-! ### ShiftVector -/

abbrev shiftMeasure := volume.restrict shiftDomain
abbrev ShiftSpace := Lp ℂ 2 shiftMeasure

lemma shift_norm (g : ShiftSpace) :
    ‖g‖^2 = ∫ x in shiftDomain, ‖g x‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) g g)]
  exact integral_congr_ae (Eventually.of_forall fun _ =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _).symm)

def shiftScale (X θ T t s x : ℝ) : ℂ := √(shiftWeight X θ T t s x)

lemma shiftScale_sq (xp : 1 ≤ X) (θ T t s x : ℝ) :
    ‖shiftScale X θ T t s x‖^2 = shiftWeight X θ T t s x := by
  rw [shiftScale,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sq_sqrt (shiftWeight_nn (zero_le_one.trans xp) _ _ _ _ _)]

lemma shift_vector (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (f : SourcePoint → ℝ → ℂ) (mf : ∀ z, Measurable (f z))
    (hi : ∀ z, IntegrableOn (fun x => ‖f z x‖^2) shiftDomain) :
    ∃ u : SourcePoint → ShiftSpace, ∀ z,
      ⇑(u z) =ᵐ[shiftMeasure] fun x => shiftScale X θ T t s x * f z x := by
  have sm : Measurable (shiftScale X θ T t s) :=
    Complex.measurable_ofReal.comp (shiftWeight_meas X θ T t s).sqrt
  have l (z) : MemLp (fun x => shiftScale X θ T t s x * f z x) 2 shiftMeasure := by
    apply (memLp_two_iff_integrable_sq_norm (f:=fun x => shiftScale X θ T t s x * f z x)
      (sm.mul (mf z)).aestronglyMeasurable).mpr
    simp only [norm_mul,mul_pow,shiftScale_sq xp]
    exact shift_mul_int xp th ss T t (hi z)
  exact ⟨fun z => (l z).toLp _,fun z => (l z).coeFn_toLp⟩

lemma shift_vector_norm (xp : 1 ≤ X) (θ T t s : ℝ) {f : ℝ → ℂ} {u : ShiftSpace}
    (h : ⇑u =ᵐ[shiftMeasure] fun x => shiftScale X θ T t s x * f x) :
    ‖u‖^2 = shiftForm X θ T t s (fun x => ‖f x‖^2) := by
  rw [shift_norm,shiftForm]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx,norm_mul,mul_pow,shiftScale_sq xp]

end

section
variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}

variable {u : SourcePoint → ShiftSpace} {S : Finset SourcePoint}

/-! ### ShiftSynthesis -/

def shiftRep (hw : ContDiff ℝ ∞ w) (X θ T t s W B : ℝ) (i : ℕ)
    (u : SourcePoint → ShiftSpace) := ∀ z,
      ⇑(u z) =ᵐ[shiftMeasure] fun x =>
        shiftScale X θ T t s x * arcOperator hw X W B i (unitSource z) x

lemma shift_expand_norm (hw : ContDiff ℝ ∞ w) (xp : 1 ≤ X)
    (rep : shiftRep hw X θ T t s W B i u)
    (hs : S ⊆ fullWindow X (2^i) B) (b : SourcePoint → ℂ) :
    ‖∑ z ∈ S, b z • u z‖^2 =
      shiftForm X θ T t s (fun x => ‖arcOperator hw X W B i
        (fun z => if z ∈ S then b z else 0) x‖^2) := by
  refine shift_vector_norm xp θ T t s
    (f:=arcOperator hw X W B i (fun z => if z ∈ S then b z else 0)) ?_
  have m (z) : (⇑(b z • u z)) =ᵐ[shiftMeasure] fun x =>
      b z * (shiftScale X θ T t s x * arcOperator hw X W B i (unitSource z) x) := by
    filter_upwards [Lp.coeFn_smul (b z) (u z),rep z] with x h k
    simp only [h,Pi.smul_apply,smul_eq_mul,k]
  filter_upwards [Lp.coeFn_finsetSum S (fun z => b z • u z),
    ae_all_iff.mpr m,ae_restrict_mem measurableSet_Ioc] with x hx h hx'
  rw [hx,Finset.sum_apply,← basis_sum hw xp W S hs b hx',mul_sum]
  exact sum_congr rfl fun z _ => (h z).trans (mul_left_comm _ _ _)

def shiftBudget (X W : ℝ) := 6*log (2*X)^2 * operatorCost X W

theorem shift_family (hw : ContDiff ℝ ∞ w) (hb : ∀ v, ‖w v‖ ≤ 1)
    (xp : 1 < X) (wp : 0 < W) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (rep : shiftRep hw X θ T t s W B i u)
    (hs : S ⊆ fullWindow X (2^i) B) (b : SourcePoint → ℂ) :
    ‖∑ z ∈ S, b z • u z‖^2 ≤ shiftBudget X W * ∑ z ∈ S, ‖b z‖^2 := by
  let c := fun z => if z ∈ S then b z else 0
  have m := operator8 hw hb xp wp B i c
  rw [intervalIntegral.integral_of_le zero_le_one] at m
  have e : (∑ z ∈ fullWindow X (2^i) B, ‖c z‖^2) = ∑ z ∈ S, ‖b z‖^2 := by
    rw [← sum_subset hs (fun z _ hz => by simp [c,hz])]
    exact sum_congr rfl fun _ hz => by simp [c,hz]
  rw [e] at m
  rw [shift_expand_norm hw xp.le rep hs b,shiftBudget,mul_assoc]
  exact (shift_upper xp.le th ss T t (operator_integrable hw xp wp B i c)
    (fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left m (by positivity))

end

section
variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}

/-! ### ShiftCoordinate -/

lemma shift_wrap (X θ T t s : ℝ) (U : ℝ → ℝ) :
    shiftForm X θ T t s (circleWrap U) = shiftForm X θ T t s U := by
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hx => by
    rw [circleWrap,periodPoint_self hx]

lemma shift_wrap_int (hi : IntegrableOn U shiftDomain) :
    IntegrableOn (circleWrap U) shiftDomain :=
  hi.congr_fun (fun _ hx => by rw [circleWrap,periodPoint_self hx]) measurableSet_Ioc

def shiftLoss (X D η : ℝ) := basisCost X D η * (1+log X) * (8*log (2*X)^2)

lemma shiftLoss_nn (xp : 1 ≤ X) (D η : ℝ) : 0 ≤ shiftLoss X D η := by
  have a := basisCost_nn X D η
  have b := log_nonneg xp
  unfold shiftLoss
  positivity

theorem shift_coordinate (xp : 1 < X) (wp : 0 < W) (th : θ ≤ 1/2)
    (ss : s = 1 ∨ s = -1) (tp : 0 < T) (u : |t| ≤ T/(2*X))
    (decay : decayAt X W η D) (m : z ∈ fullWindow X (2^i) B) :
    shiftForm X θ T t s (basisSquare X W η B i z) ≤
      shiftLoss X D η * gridCost X T (X^θ) := by
  have hi : IntegrableOn (basisSquare X W η B i z) shiftDomain :=
    operator_integrable _ xp wp _ _ _
  have gp := gridCost_nonnegative (zero_lt_one.trans xp) T (X^θ)
  have lp := log_pos xp
  have bp := basisCost_nn X D η
  rw [← shift_wrap]
  refine (shift_column xp.le th ss T t (circleWrap_periodic _) (shift_wrap_int hi)
    (K:=basisCost X D η * ((1+log X)*gridCost X T (X^θ))) (by positivity)
    (fun x _ => basis_probes xp th ss tp u decay m x)).trans_eq ?_
  unfold shiftLoss
  ring

end

section
variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}
variable {G δ ν σ A C : ℝ}

/-! ### ShiftSelection -/

def selectedPrice (X D η C W : ℝ) :=
  (log X^C)^(32/31:ℝ) * (shiftBudget X W)^(30/31:ℝ) * (shiftLoss X D η)^(1/31:ℝ)

lemma shiftBudget_nn (xp : 1 < X) (wp : 0 < W) : 0 ≤ shiftBudget X W := by
  have := zero_lt_one.trans xp
  unfold shiftBudget operatorCost
  positivity

theorem shift_selection (xp : 1 < X) (wp : 0 < W) (th : θ ≤ 1/2)
    (ss : s = 1 ∨ s = -1) (tp : 0 < T) (ut : |t| ≤ T/(2*X))
    (hp : 0 < η) (hu : η ≤ 1) (decay : decayAt X W η D)
    {S : Finset SourcePoint} (hs : S ⊆ fullWindow X (2^i) B) (b : SourcePoint → ℂ)
    (moment : (∑ z ∈ S, ‖b z‖^(31/16:ℝ)) ≤ log X^C) :
    shiftForm X θ T t s (fun x => ‖arcOperator (primeCutoff_smooth η) X W B i
      (fun z => if z ∈ S then b z else 0) x‖^2) ≤
      selectedPrice X D η C W * gridCost X T (X^θ)^(1/31:ℝ) := by
  let hw := primeCutoff_smooth η
  obtain ⟨u,h⟩ := shift_vector xp.le th ss T t (fun z => arcOperator hw X W B i (unitSource z))
    (fun _ => arcOperator_measurable ..) (fun _ => operator_integrable hw xp wp _ _ _)
  have rep : shiftRep hw X θ T t s W B i u := h
  have a := shift_family hw (fun v => (primeCutoff_bounds hp hu v).1) xp wp th ss rep hs
  have c (z) (hz : z ∈ S) : ‖u z‖^2 ≤ shiftLoss X D η * gridCost X T (X^θ) := by
    rw [shift_vector_norm xp.le θ T t s (h z)]
    exact shift_coordinate xp wp th ss tp ut decay (hs hz)
  have l := shiftLoss_nn xp.le D η
  have p := gridCost_nonnegative (zero_lt_one.trans xp) T (X^θ)
  rw [← shift_expand_norm hw xp.le rep hs b]
  refine (shift_dual moment (shiftBudget_nn xp wp) (mul_nonneg l p) a c).trans_eq ?_
  rw [mul_rpow l p,← mul_assoc]
  rfl

lemma selected_box (r : GaussReduction X G B δ θ ν σ A C) (th : θ ≤ 1/2)
    (ss : s = 1 ∨ s = -1) (tp : 0 < T) (ut : |t| ≤ T/(2*X))
    {k : ℕ} (hk : k < 5) {u : Indices (slots k)}
    (m : u ∈ activeSet (slots k) (depth X) X (primeWidth X G))
    (fu : (2:ℝ)^i ≤ X^(1/2:ℝ))
    (decay : decayAt X (volumeScale (slots k) (extendIndex u)) (primeWidth X G) D) :
    shiftForm X θ T t s (fun x => ‖gridPickedOp X G B σ i x k u‖^2) ≤
      selectedPrice X D (primeWidth X G) C (volumeScale (slots k) (extendIndex u)) *
      gridCost X T (X^θ)^(1/31:ℝ) := by
  have b := r.boxes (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) fu _ hk _ m
  exact shift_selection r.scale (zero_lt_one.trans_le (volume_one ..)) th ss tp ut
    r.width.1 r.width.2 decay (filter_subset ..) _ b.moment

/-! ### ShiftLossLog -/

lemma shift_width_log (gp : 0 ≤ G) : LogBound (fun X => (primeWidth X G)⁻¹) := by
  obtain ⟨a,p,h⟩ := LogBound.lg.rpow (by positivity : 0 ≤ 2*G+40)
  refine ⟨a,p,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with X m xp
  rw [primeWidth,rpow_neg (log_pos xp).le,inv_inv]
  exact m

def largeBudget (X η : ℝ) :=
  6*log (2*X)^2 * (12*(1024*η⁻¹)*exp 16*(1+log X)^2)

def selectedMajor (X D G C : ℝ) :=
  (log X^C)^(32/31:ℝ) * (largeBudget X (primeWidth X G))^(30/31:ℝ) *
    (shiftLoss X D (primeWidth X G))^(1/31:ℝ)

lemma selected_major (xp : 1 < X) (wp : 0 < W) (hp : 0 < primeWidth X G)
    (low : primeWidth X G * X ≤ 1024*W) (D C : ℝ) :
    selectedPrice X D (primeWidth X G) C W ≤ selectedMajor X D G C := by
  have h := log_pos xp
  have d := shiftLoss_nn xp.le D (primeWidth X G)
  have b : X/W ≤ 1024*(primeWidth X G)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ wp hp]
    linarith
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (shiftBudget_nn xp wp) ?_ (by norm_num : (0:ℝ) ≤ 30/31))
    (by positivity)) (by positivity)
  unfold shiftBudget operatorCost largeBudget
  gcongr

lemma selected_major_log (gp : 0 ≤ G) (dp : 0 < D) (cp : 0 ≤ C) :
    LogBound (fun X => selectedMajor X D G C) := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have k := shift_width_log gp
  have a := LogBound.const (by norm_num : (0:ℝ) ≤ 6)
  have e := LogBound.const (by positivity : 0 ≤ exp 16)
  have t := LogBound.twice.pow 2
  have w := (LogBound.const (by norm_num : (0:ℝ) ≤ 1024)).mul k
  have q := (a.mul t).mul ((((LogBound.const (by norm_num : (0:ℝ) ≤ 12)).mul w).mul e).mul (l.pow 2))
  have r := (LogBound.const (by norm_num : (0:ℝ) ≤ 2)).mul
    (((LogBound.const dp.le).mul (k.pow 3)).pow 2)
  have z := ((((a.mul l).pow 2).mul r).mul l).mul
    ((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul t)
  simp only [selectedMajor,shiftLoss,basisCost,coordinateCost,div_eq_mul_inv D,← inv_pow]
  exact (((LogBound.lg.rpow cp).rpow (by norm_num : (0:ℝ) ≤ 32/31)).mul
    (q.rpow (by norm_num : (0:ℝ) ≤ 30/31))).mul (z.rpow (by norm_num : (0:ℝ) ≤ 1/31))

end

section
open LixiangAnalyticNumberTheory.ExponentialSums
variable {ε r : ℝ}

/-! ### RemainderTau -/

/-- Uniform divisor bound, also for the X^40 Fourier cutoff. -/
theorem tau_polynomial (ep : 0 < ε) (rp : 0 < r) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, (q:ℝ) ≤ X^r → (q.divisors.card:ℝ) ≤ X^ε := by
  obtain ⟨C,cp,h⟩ := card_divisors_le_rpow (by positivity : 0 < (ε/2)/r)
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop (by positivity : 0 < ε/2)).eventually
    (eventually_ge_atTop C)] with X xp l
  have p := zero_lt_one.trans xp
  intro q u
  by_cases b : q = 0
  · subst q
    simpa using (show 0 ≤ X^ε by positivity)
  refine (h q (Nat.one_le_iff_ne_zero.mpr b)).trans ?_
  refine (mul_le_mul l (rpow_le_rpow (Nat.cast_nonneg _) u (by positivity : 0 ≤ (ε/2)/r))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← rpow_mul p.le,mul_div_cancel₀ _ rp.ne',← rpow_add p,add_halves]

lemma shift_log_absorb (C : ℝ) (ep : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, log X^C ≤ X^ε := by
  filter_upwards [eventually_gt_atTop 1,
    (isLittleO_log_rpow_rpow_atTop C ep).bound zero_lt_one] with X xp b
  have x := zero_lt_one.trans xp
  have l := log_pos xp
  rwa [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < log X^C),
    abs_of_pos (by positivity : 0 < X^ε)] at b

end

section
variable {D₁ D₂ G C ε ρ : ℝ}

/-! ### RemainderBudget -/

lemma shift_depth_log : LogBound (fun X => (depth X:ℝ)+1) := by
  obtain ⟨A,ap,h⟩ := (LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul
    ((LogBound.const zero_le_one).add LogBound.lg)
  refine ⟨A,ap,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with X m xp
  exact ⟨by positivity,(depth_bound xp).trans m.2⟩

lemma arcLoss_log {H : ℝ → ℝ} (h : LogBound H) : LogBound (fun X => arcLoss X (H X)) := by
  have q := LogBound.const (zero_le_one.trans heightCost_one)
  have m := (LogBound.const (by norm_num : (0:ℝ) ≤ 6)).mul
    ((LogBound.const zero_le_one).add LogBound.lg)
  exact ((m.pow 3).mul q).mul (((LogBound.const
    (by positivity : (0:ℝ) ≤ 1024^4)).mul q).mul h)

lemma bandBudget_log (p : 0 < D₁) (q : 0 < D₂) (g : 0 ≤ G) :
    LogBound (fun X => bandBudget X G D₁ D₂ 1) := by
  have r := shift_width_log g
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have h := LogBound.const (by norm_num : (0:ℝ) ≤ 8)
  have y := LogBound.const (by norm_num : (0:ℝ) ≤ 2)
  have f := (LogBound.const (by norm_num : (0:ℝ) ≤ 1024)).mul ((h.mul l).pow 10)
  have b := ((LogBound.const zero_le_one).pow 3).mul
    (((LogBound.const (by norm_num : (0:ℝ) ≤ 300)).mul l).pow 30)
  have v := ((shift_depth_log.mul y).mul ((f.pow 4).mul b))
  have a : LogBound (fun X => D₁/primeWidth X G^2) := by
    simp only [div_eq_mul_inv,← inv_pow]
    exact (LogBound.const p.le).mul (r.pow 2)
  have c : LogBound (fun X => D₂/primeWidth X G^5) := by
    simp only [div_eq_mul_inv,← inv_pow]
    exact (LogBound.const q.le).mul (r.pow 5)
  have u := (LogBound.const (show 0 ≤ (2:ℝ)^69 + 4*(2+arcEdge)^2 by positivity)).mul a
  have z := (h.mul c).mul c
  have w := (LogBound.const (by norm_num : (0:ℝ) ≤ 262144)).mul ((h.mul z).mul z)
  exact v.mul ((arcLoss_log ((LogBound.const
    (by norm_num : (0:ℝ) ≤ 4)).mul (u.pow 4))).add (y.mul (arcLoss_log w)))

lemma band_cost_absorb (p : 0 < D₁) (q : 0 < D₂) (g : 0 ≤ G) (c : 0 ≤ C)
    (ep : 0 < ε) (ρ : ℝ) :
    ∀ᶠ X : ℝ in atTop, bandBudget X G D₁ D₂ (X^(ε/6)) * (log X^C * X^(-ρ)) ≤
      X^(-ρ+ε) := by
  obtain ⟨A,_,h⟩ := (bandBudget_log p q g).mul (LogBound.lg.rpow c)
  filter_upwards [h,shift_log_absorb A (by positivity : 0 < ε/2),eventually_gt_atTop 1]
    with X m k xp
  have a := zero_lt_one.trans xp
  calc
    _ = (bandBudget X G D₁ D₂ 1 * log X^C) * ((X^(ε/6))^3 * X^(-ρ)) := by
      unfold bandBudget bandTotalCost bandLayerCost
      ring
    _ ≤ X^(ε/2) * ((X^(ε/6))^3 * X^(-ρ)) :=
      mul_le_mul_of_nonneg_right (m.2.trans k) (by positivity)
    _ = _ := by
      rw [← rpow_mul_natCast a.le,← rpow_add a,← rpow_add a]
      congr 1
      push_cast
      ring

end

section
variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}
variable {G δ ν σ A C : ℝ}

variable {ε : ℝ}

/-! ### RemainderCircle -/

def FourthBound (X G B σ ρ ε : ℝ) : Prop :=
  IntegrableOn (fun x => circleOther X G B σ x ^ 4) shiftDomain ∧
  X * (∫ x in shiftDomain, circleOther X G B σ x ^ 4) ≤ X^(-ρ+ε)

/-- The cost of the divisor multiplicity and every fixed logarithmic loss
    is absorbed without sacrificing the entire exponent gap. -/
theorem remainder23 (gp : 0 ≤ G) (cp : 0 ≤ C)
    (r : ∀ᶠ X in atTop, GaussReduction X G B δ θ ν σ A C) (ep : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, FourthBound X G B σ ((ν+θ)/2) ε := by
  obtain ⟨D₁,D₂,p,q,b⟩ := band23
  filter_upwards [r,tau_polynomial (by positivity : 0 < ε/6) (by norm_num : (0:ℝ)<1/2),
    band_cost_absorb p q gp cp ep ((ν+θ)/2)] with X h m k
  obtain ⟨i,j⟩ := b h m
  rw [neg_div] at j
  exact ⟨i,j.trans k⟩

lemma circleR_nonneg (X G B σ x : ℝ) : 0 ≤ circleR X G B σ x :=
  le_min (sq_nonneg _) (sq_nonneg _)

lemma circleR_periodic (X G B σ : ℝ) : Function.Periodic (circleR X G B σ) 1 := by
  intro x
  unfold circleR
  rw [circleWrap_periodic _ x,show ‖primeWave X (x+1)‖^2 = ‖primeWave X x‖^2 from
    primeSquare_period X x]

lemma remainder_square {ρ : ℝ} (xp : 1 < X) (h : FourthBound X G B σ ρ ε) :
    IntegrableOn (fun x => circleR X G B σ x ^ 2) shiftDomain ∧
    X * (∫ x in shiftDomain, circleR X G B σ x ^ 2) ≤ X^(-ρ+ε) := by
  have m (x) (hx : x ∈ shiftDomain) :
      circleR X G B σ x ^ 2 ≤ circleOther X G B σ x ^ 4 := by
    refine (pow_le_pow_left₀ (circleR_nonneg ..) (min_le_right _ _) 2).trans_eq ?_
    rw [circleWrap,periodPoint_self hx,← pow_mul]
  have i : IntegrableOn (fun x => circleR X G B σ x ^ 2) shiftDomain := by
    refine Integrable.mono' h.1 ((circleR_measurable ..).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact m x hx
  exact ⟨i,(mul_le_mul_of_nonneg_left (setIntegral_mono_on i h.1 measurableSet_Ioc m)
    (zero_lt_one.trans xp).le).trans h.2⟩

end

section
variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}
variable {G δ ν σ A C : ℝ}

/-! ### ShiftEndpoint -/

def pickedSquare (X G B σ : ℝ) := circleWrap (fun x => circleChosen X G B σ x ^ 2)

def ChosenBound (X θ G B σ P : ℝ) : Prop :=
  IntegrableOn (fun x => circleChosen X G B σ x ^ 2) shiftDomain ∧
  let T := log X^P
  ∀ t : ℝ, |t| ≤ T/(2*X) →
    minorForm X θ T t (pickedSquare X G B σ) (primeSquare X) ≤ log X^(-G-10) ∧
    minorForm X θ T t (primeSquare X) (pickedSquare X G B σ) ≤ log X^(-G-10)

theorem chosen21 (gp : 0 ≤ G) (th : θ < 1/2) (cp : 0 ≤ C)
    (r : ∀ᶠ X in atTop, GaussReduction X G B δ θ ν σ A C) :
    ∃ P₀ : ℝ, 4*G < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ᶠ X : ℝ in atTop,
      ChosenBound X θ G B σ P := by
  obtain ⟨D,dp,d⟩ := coordinate_decay
  obtain ⟨L,_,m⟩ := selected_major_log gp dp cp
  have h : ∀ᶠ X : ℝ in atTop, ∀ T t s : ℝ, 0 < T → |t| ≤ T/(2*X) → s = 1 ∨ s = -1 →
      ∀ i : ℕ, (2:ℝ)^i ≤ X^(1/2:ℝ) → ∀ k, k < 5 →
      ∀ u ∈ activeSet (slots k) (depth X) X (primeWidth X G),
        shiftForm X θ T t s (fun x => ‖gridPickedOp X G B σ i x k u‖^2) ≤
          log X^L * gridCost X T (X^θ)^(1/31:ℝ) := by
    filter_upwards [m,r] with X l g
    intro T t s tp ut ss i fu k hk u hu
    have w := (mem_filter.mp hu).2
    have wp : 0 < volumeScale (slots k) (extendIndex u) :=
      zero_lt_one.trans_le (volume_one ..)
    have p := zero_lt_one.trans g.scale
    have decay : decayAt X (volumeScale (slots k) (extendIndex u)) (primeWidth X G) D :=
      fun _ _ => d p wp w.1 w.2 g.width.1 g.width.2
    refine (selected_box g th.le ss tp ut hk hu fu decay).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((selected_major g.scale wp g.width.1 w.1 D C).trans l.2)
      (rpow_nonneg (gridCost_nonnegative p _ _) _)
  obtain ⟨P₀,lb,hp⟩ := grid_shift_outcome th h
  refine ⟨P₀,lb,fun P hP => ?_⟩
  filter_upwards [hp P hP,eventually_gt_atTop 1] with X v xp
  refine ⟨v.1,fun t u => ?_⟩
  have a := shift_minor xp.le th.le (log X^P) t (circleWrap_periodic _) (shift_wrap_int v.1)
  rw [pickedSquare,a.1,a.2,shift_wrap,shift_wrap]
  exact ⟨v.2 t 1 u (.inl rfl),v.2 t (-1) u (.inr rfl)⟩

/-! ### ShiftError -/

def err24 (X G : ℝ) := 18 * (6*log (2*X)^2 * (18 * log X^(-G-10)) + log X^(-G-10))

lemma shift_err_bound (xp : 1 < X) (th : θ ≤ 1/2)
    {b : ℝ → ℝ} (bi : IntegrableOn (fun x => b x^2) shiftDomain)
    (bb : X * (∫ x in shiftDomain, b x^2) ≤ 18 * log X^(-G-10)) (T t : ℝ) :
    let V := circleWrap (fun x => b x^2)
    let H := 6*log (2*X)^2 * (18 * log X^(-G-10))
    minorForm X θ T t V (primeSquare X) ≤ H ∧
      minorForm X θ T t (primeSquare X) V ≤ H := by
  obtain ⟨l,r⟩ := shift_minor xp.le th T t (circleWrap_periodic _) (shift_wrap_int bi)
  rw [shift_wrap] at l r
  have h := mul_le_mul_of_nonneg_left bb (by positivity : 0 ≤ 6*log (2*X)^2)
  exact ⟨l.trans_le ((shift_upper xp.le th (.inl rfl) T t bi (fun _ => sq_nonneg _)).trans h),
    r.trans_le ((shift_upper xp.le th (.inr rfl) T t bi (fun _ => sq_nonneg _)).trans h)⟩

lemma minor_wrap_add (xp : 1 ≤ X) (th : θ ≤ 1/2) (T t : ℝ)
    {V : ℝ → ℝ} (hi : IntegrableOn U shiftDomain) (ki : IntegrableOn V shiftDomain)
    (per : Function.Periodic U 1) (per' : Function.Periodic V 1) :
    minorForm X θ T t (U+V) (primeSquare X) =
      minorForm X θ T t U (primeSquare X) + minorForm X θ T t V (primeSquare X) ∧
    minorForm X θ T t (primeSquare X) (U+V) =
      minorForm X θ T t (primeSquare X) U + minorForm X θ T t (primeSquare X) V := by
  have eq (s : ℝ) (ss : s = 1 ∨ s = -1) :
      shiftForm X θ T t s (U+V) = shiftForm X θ T t s U + shiftForm X θ T t s V := by
    simp only [shiftForm,Pi.add_apply,mul_add]
    exact integral_add (shift_mul_int xp th ss T t hi) (shift_mul_int xp th ss T t ki)
  have a := shift_minor xp th T t per hi
  have b := shift_minor xp th T t per' ki
  have c := shift_minor xp th T t (per.add per') (hi.add ki)
  rw [c.1,c.2,a.1,a.2,b.1,b.2,eq 1 (.inl rfl),eq (-1) (.inr rfl)]
  exact ⟨le_rfl.antisymm le_rfl,le_rfl.antisymm le_rfl⟩

/-! ### ShiftReduction -/

def RemainingForm (X θ T t G B σ : ℝ) :=
  minorForm X θ T t (circleR X G B σ) (circleR X G B σ)

theorem replacement24 (xp : 1 < X) (th : θ ≤ 1/2)
    {P : ℝ} (ch : ChosenBound X θ G B σ P) (tu : |t| ≤ log X^P/(2*X))
    {b : ℝ → ℝ} (bi : IntegrableOn (fun x => b x^2) shiftDomain)
    (bb : X * (∫ x in shiftDomain, b x^2) ≤ 18 * log X^(-G-10))
    (m : ∀ x ∈ shiftDomain, ‖primeWave X x‖ ≤
      b x + circleChosen X G B σ x + circleOther X G B σ x) :
    minorForm X θ (log X^P) t (primeSquare X) (primeSquare X) ≤
      err24 X G + 9 * RemainingForm X θ (log X^P) t G B σ := by
  let V := circleWrap (fun x => b x^2)
  let E := pickedSquare X G B σ
  let R := circleR X G B σ
  have vi := shift_wrap_int bi
  have ei := shift_wrap_int ch.1
  have r : ∀ x, 0 ≤ R x := fun x => le_min (sq_nonneg _) (sq_nonneg _)
  have c : ∀ x, R x ≤ primeSquare X x := fun _ => min_le_left _ _
  have a := shift_compare (R:=R) (U:=V+E) (zero_lt_one.trans xp).le θ (log X^P) t
    (vi.add ei) ((circleWrap_periodic _).add (circleWrap_periodic _))
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (circleR_measurable ..) r c
    (circle_square m)
  obtain ⟨l,k⟩ := minor_wrap_add xp.le th (log X^P) t vi ei
    (circleWrap_periodic _) (circleWrap_periodic _)
  unfold V E pickedSquare at a
  rw [l,k] at a
  obtain ⟨d,e⟩ := shift_err_bound xp th bi bb (log X^P) t
  obtain ⟨p,q⟩ := ch.2 t tu
  unfold err24 RemainingForm
  unfold R at a
  unfold pickedSquare at p q
  linarith only [a,d,e,p,q]

lemma err24_absorb (G : ℝ) :
    ∀ᶠ X : ℝ in atTop, err24 X G ≤ 8000 * log X^(-G-8) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with X xp h
  have lg := log_pos xp
  have k : log (2*X) ≤ 2*log X := by
    rw [log_mul (by norm_num) (by linarith)]
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have e := pow_le_pow_left₀ (log_nonneg (by linarith : (1:ℝ) ≤ 2*X)) k 2
  rw [show -G-8 = 2+(-G-10) by ring,rpow_add lg,rpow_two,err24]
  have u := mul_le_mul_of_nonneg_right (show 18*(6*log (2*X)^2 * 18 + 1)
      ≤ 8000 * log X^2 by nlinarith [one_le_pow₀ h (n:=2)])
    (by positivity : 0 ≤ log X^(-G-10))
  linarith only [u]

/-! ### MinorReduction -/

structure MinorReduction (X θ G B σ P ρ ε : ℝ) : Prop where
  scale : 1 < X
  chosen : ChosenBound X θ G B σ P
  fourth : FourthBound X G B σ ρ ε
  integrable : IntegrableOn (fun x => circleR X G B σ x ^ 2) shiftDomain
  square : X * (∫ x in shiftDomain, circleR X G B σ x ^ 2) ≤ X^(-ρ+ε)
  compare : ∀ t : ℝ, |t| ≤ log X^P/(2*X) →
    minorForm X θ (log X^P) t (primeSquare X) (primeSquare X) ≤
      8000*log X^(-G-8) + 9 * RemainingForm X θ (log X^P) t G B σ

/-- The same coefficients, threshold and cutoff serve for (21), (23)
    and (24). Only the residual correlation remains in the comparison. -/
theorem improvedMinor (gp : 0 ≤ G) (th : θ < 1/2) :
    ∃ B ν σ P₀ : ℝ, 0 < B ∧ max θ (2/5) < ν ∧ ν < 1/2 ∧ θ < (ν+θ)/2 ∧
    0 < σ ∧ 4*G < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℝ in atTop, MinorReduction X θ G B σ P ((ν+θ)/2) ε := by
  obtain ⟨B,ν,δ,σ,A,C,bp,lo,hi,gap,_,sp,_,cp,h⟩ := improvedCircle gp th
  have r := h.mono fun _ m => m.1
  obtain ⟨P₀,p,u⟩ := chosen21 gp th cp r
  refine ⟨B,ν,σ,P₀,bp,lo,hi,gap,sp,p,?_⟩
  intro P hp ε ep
  filter_upwards [h,u P hp,remainder23 gp cp r ep,err24_absorb G] with X v a b k
  obtain ⟨g,f,_,fi,fb,m⟩ := v
  obtain ⟨i,z⟩ := remainder_square g.scale b
  refine ⟨g.scale,a,b,i,z,fun t tu => ?_⟩
  exact (replacement24 g.scale th.le a tu fi fb m).trans (add_le_add_left k _)

end

end GoldbachReview
end
