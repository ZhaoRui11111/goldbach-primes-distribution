import G12Progressions

/-! # 13　双列主项替换

用两列乘积的误差预算和可逆提升得到主弧的算术输入。
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section
namespace GoldbachReview

open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology

section
open LixiangAnalyticNumberTheory.PrimeDistribution
variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

/-! ### MajorPair -/

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

variable {m : ℕ} [NeZero q] [NeZero m]

lemma major_model_norm (xp : 0 ≤ X) (β : ℝ) (a m : ℕ) :
    ‖majorModel (2*X) β m a‖ ≤ 2*X/(m.totient:ℝ) := by
  have h : ‖∫ t in (0:ℝ)..2*X, e (β*t)‖ ≤ 1*|2*X-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => (norm_e _).le)
  rw [one_mul,sub_zero,abs_of_nonneg (by positivity : 0 ≤ 2*X)] at h
  unfold majorModel majorDensity
  split
  · rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  · rw [zero_mul,norm_zero]
    positivity

lemma major_model_total (d : q ∣ m) (ha : a.Coprime q) (xp : 0 ≤ X) (β : ℝ) :
    (∑ r ∈ majorLifts d a, ‖majorModel (2*X) β m r.val‖) ≤ 2*X/(q.totient:ℝ) := by
  rw [← sum_filter_of_ne (p:=fun r : ZMod m => r.val.Coprime m) ?_,major_unit_image d ha,
    sum_image (fun _ _ _ _ h => Units.ext h)]
  · exact continuous_mass d (ZMod.unitOfCoprime a ha)
      (fun u => majorModel (2*X) β m (u:ZMod m).val)
      (fun _ _ => major_model_norm xp β _ _)
  · intro r _ h
    by_contra n
    simp [majorModel,majorDensity,n] at h

lemma major_partner_total (d : q ∣ m) (x1 : 1 ≤ X) (qx : (q:ℝ) ≤ 2*X)
    (a N : ℕ) (β : ℝ) :
    (∑ r ∈ majorLifts d a, ‖majorColumn (2*X) β m ((N:ZMod m)-r).val‖) ≤
      2*(2*X)/q * log (2*X) := by
  refine (sum_le_sum fun _ _ => major_column_norm _ _ _ _).trans ?_
  rw [major_partner_mass]
  exact major_psi_bound (by linarith) le_rfl (NeZero.one_le) qx _

def majorPair (d : q ∣ m) (a N : ℕ) (X β γ : ℝ) :=
  ∑ r ∈ majorLifts d a, (majorColumn (2*X) β m r.val *
    majorColumn (2*X) γ m ((N:ZMod m)-r).val -
      majorModel (2*X) β m r.val * majorModel (2*X) γ m ((N:ZMod m)-r).val)

theorem major_pair_error (d : q ∣ m) (ha : a.Coprime q)
    (x1 : 1 ≤ X) (qx : (q:ℝ) ≤ 2*X) (N : ℕ) {γ : ℝ}
    (phase : |β| ≤ 2*T/X) (phase' : |γ| ≤ 2*T/X) :
    ‖majorPair d a N X β γ‖ ≤
      majorCost X T m * (2*(2*X)/q * log (2*X) + 2*X/(q.totient:ℝ)) := by
  have mp : 1 ≤ m := NeZero.one_le
  have cp : 0 ≤ majorCost X T m :=
    (norm_nonneg _).trans (major_column_bound x1 mp 0 phase)
  exact replace_columns (majorLifts d a)
    (fun r => majorColumn (2*X) β m r.val)
    (fun r => majorColumn (2*X) γ m ((N:ZMod m)-r).val)
    (fun r => majorModel (2*X) β m r.val)
    (fun r => majorModel (2*X) γ m ((N:ZMod m)-r).val)
    cp (fun _ _ => major_column_bound x1 mp _ phase)
      (fun _ _ => major_column_bound x1 mp _ phase')
      (major_partner_total d x1 qx a N γ) (major_model_total d ha (by linarith) β)

end

section
open LixiangAnalyticNumberTheory.PrimeDistribution
variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

/-! ### MajorBudget -/

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

def majorPairBound (X T : ℝ) (q s : ℕ) :=
  majorCost X T (q*s) * (2*(2*X)/q * log (2*X) + 2*X/(q.totient:ℝ))

lemma major_pair_scale (x1 : 1 ≤ X) (lg : 1 ≤ log (2*X)) (qp : 1 ≤ q) :
    (q:ℝ) * (2*(2*X)/q * log (2*X) + 2*X/(q.totient:ℝ)) ≤
      6*log (2*X)*X*tau q := by
  have xp : 0 < X := by linarith
  have lp : 0 < log (2*X) := by linarith
  have p := tau_ge_one_major qp
  have u : 0 < tau q := by linarith
  have h : 2*X/q.totient ≤ (2*X)*tau q/q :=
    major_main_bound (by positivity) le_rfl qp
  have t : 0 < (q:ℝ) := by exact_mod_cast qp
  rw [mul_add]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h t.le)).trans ?_
  calc
    _ = 4*log (2*X)*X + 2*X*tau q := by field_simp; ring
    _ ≤ 4*log (2*X)*X*tau q + 2*X*tau q*log (2*X) :=
      add_le_add (le_mul_of_one_le_right (by positivity) p)
        (le_mul_of_one_le_right (by positivity) lg)
    _ = _ := by ring

lemma major_cost_pos (x1 : 1 ≤ X) (tp : 0 ≤ T) (qp : 1 ≤ q) :
    0 ≤ majorCost X T q := by
  have d : 0 ≤ majorDelta X q := major_delta_nonneg (by linarith) qp
  exact add_nonneg (mul_nonneg (by positivity) d) (log_nonneg (by linarith))

lemma major_pair_budget_point (x1 : 1 ≤ X) (lg : 1 ≤ log (2*X)) (tp : 0 ≤ T)
    (qp : 1 ≤ q) (sp : 1 ≤ s) (b : ℝ) :
    tau q^b * ((q:ℝ) * majorPairBound X T q s) ≤
      6*log (2*X)*X * (tau q^(b+1)*majorCost X T (q*s)) := by
  have p : 0 < tau q := lt_of_lt_of_le zero_lt_one (tau_ge_one_major qp)
  have t := major_cost_pos x1 tp (Nat.mul_pos qp sp)
  unfold majorPairBound
  rw [mul_left_comm (q:ℝ),rpow_add_one p.ne']
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (major_pair_scale x1 lg qp) t) (by positivity : 0 ≤ tau q^b)).trans_eq ?_
  ring

theorem major_pair_budget (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P)
    (bp : 0 ≤ b) (ap : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ (log X)^P →
      (∑ q ∈ moduli X θ, tau q^b * ((q:ℝ) * majorPairBound X ((log X)^P) q s)) ≤
        X^2/log X^A := by
  obtain ⟨C,cp,l⟩ := (LogBound.const (by norm_num : (0:ℝ) ≤ 6)).mul LogBound.twice
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    l,major_cost_weighted tp tu pp (by positivity : 0 ≤ b+1) (by positivity : 0 ≤ C+A)]
    with X x1 m h e
  intro s sp su
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have lg := m.trans (log_le_log xp (by linarith : X ≤ 2*X))
  have t := sum_le_sum (s:=moduli X θ) (fun q hq =>
    major_pair_budget_point x1 lg (by positivity : 0 ≤ (log X)^P)
      (mem_Icc.mp hq).1 sp b)
  rw [← mul_sum] at t
  have u : 0 ≤ 6*log (2*X) := h.1
  refine t.trans ((mul_le_mul_of_nonneg_left (e s sp su) (mul_nonneg u xp.le)).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.2 xp.le)
    (by positivity : 0 ≤ X/log X^(C+A))).trans_eq ?_
  rw [rpow_add lp]
  field_simp

end

section
open LixiangAnalyticNumberTheory.PrimeDistribution
variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

/-! ### MajorIntegral -/

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

variable {t : ℝ}

def majorMobius (T : ℝ) (s : ℕ) : ℂ :=
  ∑ h ∈ Icc 1 ⌊T/s⌋₊, ((ArithmeticFunction.moebius h:ℤ):ℂ)

lemma major_mobius_bound (tp : 0 ≤ T) (sp : 0 < s) (q : ℕ) :
    ‖(q:ℂ)*s*majorMobius T s‖ ≤ (q:ℝ)*T := by
  have u : ‖majorMobius T s‖ ≤ T/s := calc
    _ ≤ ∑ _h ∈ Icc 1 ⌊T/s⌋₊, (1:ℝ) := by
      refine norm_sum_le_of_le _ ?_
      intro h _
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=h))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity : 0 < (s:ℝ))).mp u)
    (Nat.cast_nonneg _)

def majorPairAt (X t β : ℝ) (q s a N : ℕ) : ℂ :=
  if h : 0 < q*s then
    let _ : NeZero (q*s) := ⟨h.ne'⟩
    majorPair (Nat.dvd_mul_right q s) a N X (β+t) β
  else 0

def majorContribution (X T t : ℝ) (q s a N : ℕ) : ℂ :=
  (q:ℂ)*s*majorMobius T s *
    ∫ β in -(T/X)..T/X, majorPairAt X t β q s a N * e (-(N:ℝ)*β)

def majorTermBound (X T : ℝ) (q s : ℕ) : ℝ :=
  (2*T^2/X)*((q:ℝ)*majorPairBound X T q s)

lemma major_beta (xp : 0 < X) (tp : 0 ≤ T) (u : |t| ≤ T/(2*X))
    (v : β ∈ Set.uIoc (-(T/X)) (T/X)) :
    |β+t| ≤ 2*T/X ∧ |β| ≤ 2*T/X := by
  rw [Set.uIoc_of_le (by linarith [div_nonneg tp xp.le] : -(T/X) ≤ T/X)] at v
  have r := _root_.abs_le.mpr (show -(T/X) ≤ β ∧ β ≤ T/X from ⟨v.1.le,v.2⟩)
  have d : T/(2*X) = T/X/2 := by ring
  have z : 2*T/X = 2*(T/X) := by ring
  constructor <;> linarith [abs_add_le β t,abs_nonneg β]

theorem major_contribution_bound (x1 : 1 ≤ X) (tp : 0 ≤ T)
    (u : |t| ≤ T/(2*X)) (qp : 0 < q) (qx : (q:ℝ) ≤ 2*X) (sp : 0 < s)
    (ha : a.Coprime q) (N : ℕ) :
    ‖majorContribution X T t q s a N‖ ≤ majorTermBound X T q s := by
  have xp : 0 < X := by linarith
  have h : 0 < q*s := Nat.mul_pos qp sp
  let iq : NeZero q := ⟨qp.ne'⟩
  let im : NeZero (q*s) := ⟨h.ne'⟩
  have m (β : ℝ) (v : β ∈ Set.uIoc (-(T/X)) (T/X)) :
      ‖majorPairAt X t β q s a N * e (-(N:ℝ)*β)‖ ≤ majorPairBound X T q s := by
    rw [norm_mul,norm_e,mul_one,majorPairAt,dite_eq_left h]
    obtain ⟨b,c⟩ := major_beta xp tp u v
    exact major_pair_error (Nat.dvd_mul_right q s) ha x1 qx N b c
  have e := intervalIntegral.norm_integral_le_of_norm_le_const m
  rw [sub_neg_eq_add,abs_of_nonneg (by positivity : 0 ≤ T/X + T/X)] at e
  rw [majorContribution,norm_mul]
  refine (mul_le_mul (major_mobius_bound tp sp q) e (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold majorTermBound
  ring

end

section
open LixiangAnalyticNumberTheory.PrimeDistribution
variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

/-! ### MajorContinuous -/

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

lemma major_column_continuous (X : ℝ) (q a : ℕ) :
    Continuous (fun β => majorColumn X β q a) := by
  unfold majorColumn e
  fun_prop

lemma major_model_continuous (X : ℝ) (q a : ℕ) :
    Continuous (fun β => majorModel X β q a) := by
  have t : Continuous (fun p : ℝ × ℝ => e (p.1*p.2)) := by unfold e; fun_prop
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun β t : ℝ => e (β*t)) t 0 X)

theorem major_pair_continuous (X t : ℝ) (q s a N : ℕ) :
    Continuous (fun β => majorPairAt X t β q s a N) := by
  by_cases h : 0 < q*s
  · simp only [majorPairAt,dite_eq_left h,majorPair]
    refine continuous_finsetSum _ fun r _ => ?_
    exact (((major_column_continuous _ _ _).comp (continuous_id'.add continuous_const)).mul
      (major_column_continuous _ _ _)).sub
      (((major_model_continuous _ _ _).comp (continuous_id'.add continuous_const)).mul
      (major_model_continuous _ _ _))
  · simp only [majorPairAt,dite_eq_right h]
    exact continuous_const

theorem major_pair_interval (X T t : ℝ) (q s a N : ℕ) :
    IntervalIntegrable (fun β => majorPairAt X t β q s a N * e (-(N:ℝ)*β))
      volume (-(T/X)) (T/X) :=
  ((major_pair_continuous X t q s a N).mul (major_wave_cont (-(N:ℝ)))).intervalIntegrable _ _

end

section
open LixiangAnalyticNumberTheory.PrimeDistribution
variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

/-! ### MajorReplacement -/

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

variable {t : ℝ}

def majorReplacement (X T t : ℝ) (q a N : ℕ) :=
  ∑ s ∈ Icc 1 ⌊T⌋₊, majorContribution X T t q s a N

def majorReplacementBound (X T : ℝ) (q : ℕ) :=
  ∑ s ∈ Icc 1 ⌊T⌋₊, majorTermBound X T q s

lemma major_replacement_point (x1 : 1 ≤ X) (tp : 0 ≤ T)
    (u : |t| ≤ T/(2*X)) (qp : 0 < q) (qx : (q:ℝ) ≤ 2*X)
    (ha : a.Coprime q) (N : ℕ) :
    ‖majorReplacement X T t q a N‖ ≤ majorReplacementBound X T q :=
  norm_sum_le_of_le _ fun _ h => major_contribution_bound x1 tp u qp qx (mem_Icc.mp h).1 ha N

lemma major_replacement_sum (xp : 0 < X) (tp : 0 ≤ T)
    {D : ℝ} (dp : 0 ≤ D)
    (h : ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ T →
      (∑ q ∈ moduli X θ, tau q^b * ((q:ℝ) * majorPairBound X T q s)) ≤ D) :
    (∑ q ∈ moduli X θ, tau q^b * majorReplacementBound X T q) ≤
      T*(2*T^2/X*D) := by
  unfold majorReplacementBound majorTermBound
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _s ∈ Icc 1 ⌊T⌋₊, 2*T^2/X*D := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨sp,sl⟩ := mem_Icc.mp hs
      have su := (Nat.cast_le.mpr sl).trans (Nat.floor_le tp)
      simp only [mul_left_comm (tau _^b) (2*T^2/X),← mul_sum]
      exact mul_le_mul_of_nonneg_left (h s sp su) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le tp) (by positivity)

lemma major_replacement_absorb (xp : 0 < X) (lp : 2 ≤ log X) (A P : ℝ) :
    log X^P*(2*(log X^P)^2/X*(X^2/log X^(A+3*P+1))) ≤ X/log X^A := by
  have lg : 0 < log X := by linarith
  rw [rpow_add_one lg.ne',rpow_add lg,mul_comm 3 P,rpow_mul lg.le]
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
  field_simp
  exact lp

/-- The full post-inversion replacement error, including the Mobius
    coefficient, summation over s, integration, and arbitrary real row
    weight. The same majorant works for all modulations and residues. -/
theorem major_replacement (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P)
    (bp : 0 ≤ b) (ap : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, let T := log X^P;
    (∀ q ∈ moduli X θ, 0 ≤ majorReplacementBound X T q ∧
      ∀ (a N : ℕ) (t : ℝ), a.Coprime q → |t| ≤ T/(2*X) →
        ‖majorReplacement X T t q a N‖ ≤ majorReplacementBound X T q) ∧
    (∑ q ∈ moduli X θ, tau q^b * majorReplacementBound X T q) ≤ X/log X^A := by
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    major_pair_budget tp tu pp bp (by positivity : 0 ≤ A+3*P+1)] with X x1 lg t
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have u : 0 ≤ log X^P := by positivity
  refine ⟨?_,(major_replacement_sum xp u (by positivity) t).trans
    (major_replacement_absorb xp lg A P)⟩
  intro q hq
  obtain ⟨qp,qb⟩ := mem_Icc.mp hq
  have v : (q:ℝ) ≤ X := (Nat.cast_le.mpr qb).trans
    ((Nat.floor_le (by positivity)).trans (rpow_le_self_of_one_le x1 (by linarith)))
  refine ⟨(norm_nonneg _).trans (major_replacement_point (t:=0) x1 u
    (by rw [abs_zero]; positivity) qp (by linarith) (Nat.coprime_one_left q) 0),?_⟩
  intro a N t ha hy
  exact major_replacement_point x1 u hy qp (by linarith) ha N

end

section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.AnalyticTools.Summation
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
variable {q l h s N : ℕ}

/-! ### MajorOrthogonality -/

lemma major_sum_std (N : ℕ) [NeZero N] (z : ℤ) :
    (∑ a ∈ range N, e ((a:ℝ)*z/N)) = ∑ a : ZMod N, ZMod.stdAddChar (a*(z:ZMod N)) := by
  refine sum_bij (fun a _ => (a:ZMod N)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a ha b hb eq
    have d := congrArg ZMod.val eq
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.mod_eq_of_lt (mem_range.mp hb)] at d
  · intro a _
    exact ⟨a.val,mem_range.mpr a.val_lt,ZMod.natCast_zmod_val _⟩
  · intro a _
    have d := ZMod.stdAddChar_coe (N:=N) ((a:ℤ)*z)
    unfold e
    push_cast at d ⊢
    rw [d]
    congr 1
    ring

theorem major_integer_orthogonality (p : 0 < N) (z : ℤ) :
    (∑ a ∈ range N, e ((a:ℝ)*z/N)) = if (N:ℤ) ∣ z then (N:ℂ) else 0 := by
  let inst : NeZero N := ⟨p.ne'⟩
  rw [major_sum_std N z,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N),ZMod.card]
  by_cases d : (N:ℤ) ∣ z <;> simp [ZMod.intCast_zmod_eq_zero_iff_dvd,d]

lemma major_mobius_indicator (lp : 0 < l) (a : ℕ) :
    (∑ h ∈ l.divisors with h ∣ a, (μ h:ℂ)) = if a.Coprime l then 1 else 0 := by
  have same : l.divisors.filter (fun h => h ∣ a) = (a.gcd l).divisors := by
    ext h
    have p := Nat.gcd_pos_of_pos_right a lp
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,lp.ne',p.ne',
      ne_eq,not_false_eq_true,true_and,and_comm]
  have hs := congrArg (fun f : ArithmeticFunction ℂ => f (a.gcd l))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℂ))
  change ((μ : ArithmeticFunction ℂ) * ζ) (a.gcd l) =
    (1 : ArithmeticFunction ℂ) (a.gcd l) at hs
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hs
  rw [same]
  exact hs

lemma major_center_restrict (hp : 0 < h) (s : ℕ) (z : ℤ) :
    (∑ a ∈ range (h*s) with h ∣ a, e ((a:ℝ)*z/(h*s:ℕ))) =
      ∑ u ∈ range s, e ((u:ℝ)*z/s) := by
  symm
  refine sum_bij (fun u _ => h*u) ?_ ?_ ?_ ?_
  · intro u hu
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hu) hp),
      Nat.dvd_mul_right h u⟩
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left hp eq
  · intro a ha
    obtain ⟨m,u,k⟩ := mem_filter.mp ha
    subst a
    exact ⟨u,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp m)),rfl⟩
  · intro u _
    push_cast
    field_simp

/-! ### MajorInversion -/

def majorCenter (q l : ℕ) (z : ℤ) :=
  ∑ a ∈ range (q*l) with a.Coprime l, e ((a:ℝ)*z/(q*l:ℕ))

def majorOrthogonal (q s : ℕ) (z : ℤ) : ℂ :=
  if ((q*s:ℕ):ℤ) ∣ z then ((q*s:ℕ):ℂ) else 0

lemma major_multiples_orthogonal (qp : 0 < q) (lp : 0 < l) (dh : h ∣ l) (z : ℤ) :
    (∑ a ∈ range (q*l) with h ∣ a, e ((a:ℝ)*z/(q*l:ℕ))) =
    majorOrthogonal q (l/h) z := by
  have hp := Nat.pos_of_dvd_of_pos dh lp
  have sp := Nat.div_pos (Nat.le_of_dvd lp dh) hp
  have e : q*l = h*(q*(l/h)) := by rw [mul_left_comm,Nat.mul_div_cancel' dh]
  rw [e,major_center_restrict hp,major_integer_orthogonality (Nat.mul_pos qp sp)]
  rfl

theorem major_center_mobius (qp : 0 < q) (lp : 0 < l) (z : ℤ) :
    majorCenter q l z =
    ∑ h ∈ l.divisors, (μ h:ℂ) * majorOrthogonal q (l/h) z := by
  let F := fun a : ℕ => e ((a:ℝ)*z/(q*l:ℕ))
  calc
    _ = ∑ a ∈ range (q*l), (∑ h ∈ l.divisors with h ∣ a, (μ h:ℂ)) * F a := by
      rw [majorCenter,sum_filter]
      refine sum_congr rfl fun a _ => ?_
      rw [major_mobius_indicator lp]
      split <;> simp [F]
    _ = _ := by
      simp only [sum_filter,sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun h hh => ?_
      rw [← major_multiples_orthogonal qp lp (Nat.dvd_of_mem_divisors hh) z,
        sum_filter,mul_sum]
      exact sum_congr rfl fun a _ => by split <;> simp [F]

lemma major_swap_divisors (N : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ l ∈ Icc 1 N, ∑ h ∈ l.divisors, F h (l/h)) =
    ∑ s ∈ Icc 1 N, ∑ h ∈ Icc 1 (N/s), F h s := by
  rw [← sum_Icc_divisors_mul N N (fun s h => F h s)]
  refine sum_congr rfl fun l hl => ?_
  rw [filter_true_of_mem (fun s hs =>
    (Nat.le_of_dvd (mem_Icc.mp hl).1 (Nat.dvd_of_mem_divisors hs)).trans (mem_Icc.mp hl).2)]
  exact (Nat.sum_divisorsAntidiagonal F).symm.trans (Nat.sum_divisorsAntidiagonal' F)

/-- Equation (3), with a real truncation parameter and an arbitrary signed
    integer z. The coefficient is exactly the one used in majorContribution. -/
theorem major_inversion (qp : 0 < q) (T : ℝ) (z : ℤ) :
    (∑ l ∈ Icc 1 ⌊T⌋₊, majorCenter q l z) =
      ∑ s ∈ Icc 1 ⌊T⌋₊ with ((q*s:ℕ):ℤ) ∣ z, (q:ℂ)*s*majorMobius T s := by
  refine (sum_congr rfl (fun l hl => major_center_mobius qp (mem_Icc.mp hl).1 z)).trans ?_
  rw [major_swap_divisors ⌊T⌋₊ (fun h s => (μ h:ℂ) * majorOrthogonal q s z),sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul,majorMobius,Nat.floor_div_natCast,majorOrthogonal]
  split <;> simp [mul_comm]

end

section
variable {m q p : ℕ} [NeZero m]

/-! ### MajorFibres -/

lemma major_fibres {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype H] [DecidableEq H]
    (E : Finset G) (f : G →+ H)
    (mov : ∀ y : H, ∃ t : G, f t = y ∧ ∀ r, r+t ∈ E ↔ r ∈ E)
    (B : Finset H) :
    ((E.filter (fun r => f r ∈ B)).card:ℝ) * Fintype.card H =
      (E.card:ℝ)*B.card := by
  have uniform (y : H) : (E.filter fun r => f r = y).card = (E.filter fun r => f r = 0).card := by
    obtain ⟨t,u,v⟩ := mov y
    symm
    refine card_bij (fun r _ => r+t) ?_ (fun _ _ _ _ e => add_right_cancel e) ?_
    · intro r hr
      obtain ⟨a,b⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨(v _).mpr a,by rw [map_add,b,u,zero_add]⟩
    · intro r hr
      obtain ⟨a,b⟩ := mem_filter.mp hr
      exact ⟨r-t,mem_filter.mpr ⟨(v _).mp (by rwa [sub_add_cancel]),
        by rw [map_sub,b,u,sub_self]⟩,sub_add_cancel _ _⟩
  have count (U : Finset H) : (E.filter fun r => f r ∈ U).card =
      U.card*(E.filter fun r => f r = 0).card := by
    rw [← sum_card_fiberwise_eq_card_filter]
    simp only [uniform,sum_const,smul_eq_mul]
  have h := count univ
  rw [filter_true_of_mem (fun _ _ => mem_univ _),card_univ] at h
  rw [count,h]
  push_cast
  ring

lemma major_lifts_card [NeZero q] (d : q ∣ m) (a : ℕ) :
    ((majorLifts d a).card:ℝ)*q = m := by
  let f := ZMod.castHom d (ZMod q)
  have h := major_fibres univ f.toAddMonoidHom
    (fun y => by
      obtain ⟨r,e⟩ := ZMod.castHom_surjective d y
      exact ⟨r,e,fun _ => by simp⟩) {(a:ZMod q)}
  simpa [majorLifts,f,ZMod.card] using! h

def majorAllowed (p N : ℕ) [NeZero p] : Finset (ZMod p) := univ \ {0,↑N}

lemma major_allowed_card [NeZero p] (N : ℕ) :
    ((majorAllowed p N).card:ℝ) = p * localDensity N p := by
  rw [majorAllowed,card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),
    card_univ,ZMod.card,localDensity,mul_sub,mul_one,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne p : (p:ℝ) ≠ 0)]
  by_cases d : p ∣ N
  · simp [excluded,d,(ZMod.natCast_eq_zero_iff N p).mpr d]
  · have ne : (0:ZMod p) ≠ N := Ne.symm (mt (ZMod.natCast_eq_zero_iff N p).mp d)
    simp [excluded,d,ne]

end

section
variable {m q p : ℕ} [NeZero m] {S : Finset ℕ}

/-! ### MajorSift -/

def majorSift (d : q ∣ m) (a N : ℕ) (S : Finset ℕ) :=
  (majorLifts d a).filter fun r => ∀ j ∈ S, ∀ h : j ∣ m,
    ZMod.castHom h (ZMod j) r ≠ 0 ∧ ZMod.castHom h (ZMod j) r ≠ (N:ZMod j)

lemma major_shift (d : q ∣ m) (a N : ℕ) {t : ℕ} (td : q*(∏ j ∈ S, j) ∣ t) (r : ZMod m) :
    r+t ∈ majorSift d a N S ↔ r ∈ majorSift d a N S := by
  have tq := (Nat.dvd_mul_right q _).trans td
  have tz (j : ℕ) (hj : j ∈ S) : (t:ZMod j) = 0 :=
    (ZMod.natCast_eq_zero_iff t j).mpr
      (((dvd_prod_of_mem (fun x : ℕ => x) hj).trans (Nat.dvd_mul_left _ _)).trans td)
  simp only [majorSift,mem_filter,major_lift_test,map_add,map_natCast,
    (ZMod.natCast_eq_zero_iff t q).mpr tq,add_zero]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by
    simp only [tz j hj,add_zero]

lemma major_sift_step (d : q ∣ m) (a N : ℕ) (hp : p.Prime) (pm : p ∣ m)
    (cp : p.Coprime (q*(∏ j ∈ S,j))) :
    ((majorSift d a N (insert p S)).card:ℝ) =
      (majorSift d a N S).card * localDensity N p := by
  let ip : NeZero p := ⟨hp.ne_zero⟩
  let f := ZMod.castHom pm (ZMod p)
  have h := major_fibres (majorSift d a N S) f.toAddMonoidHom (fun y => by
    obtain ⟨t,u,v⟩ := Nat.chineseRemainder cp y.val 0
    refine ⟨t,?_,major_shift d a N (Nat.modEq_zero_iff_dvd.mp v)⟩
    change f (t:ZMod m) = y
    rw [map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr u,ZMod.natCast_zmod_val])
    (majorAllowed p N)
  have e : (majorSift d a N S).filter (fun r => f.toAddMonoidHom r ∈ majorAllowed p N) =
      majorSift d a N (insert p S) := by
    ext r
    have y (v : ZMod p) : v ∈ majorAllowed p N ↔ v ≠ 0 ∧ v ≠ N := by
      simp [majorAllowed]
    rw [mem_filter,y,majorSift,majorSift,mem_filter,mem_filter]
    constructor
    · rintro ⟨⟨u,v⟩,w⟩
      refine ⟨u,fun j hj h => ?_⟩
      rcases mem_insert.mp hj with rfl | i
      · exact w
      · exact v j i h
    · rintro ⟨u,v⟩
      exact ⟨⟨u,fun j hj => v j (mem_insert_of_mem hj)⟩,v p (mem_insert_self _ _) pm⟩
  rw [ZMod.card,major_allowed_card] at h
  apply mul_right_cancel₀ (show (p:ℝ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [← e]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using! h

lemma major_sift_product (d : q ∣ m) (a N : ℕ) (sub : S ⊆ m.primeFactors \ q.primeFactors) :
    ((majorSift d a N S).card:ℝ) =
      (majorLifts d a).card * ∏ j ∈ S, localDensity N j := by
  have qp := Nat.pos_of_dvd_of_pos d (NeZero.pos m)
  induction S using Finset.induction_on with
  | empty => simp [majorSift]
  | @insert p S hp ih =>
    have ss := (subset_insert p S).trans sub
    obtain ⟨m₁,m₂⟩ := mem_sdiff.mp (sub (mem_insert_self p S))
    obtain ⟨p₁,p₂,_⟩ := Nat.mem_primeFactors.mp m₁
    have c : p.Coprime (q*(∏ j ∈ S,j)) := by
      refine Nat.coprime_mul_iff_right.mpr ⟨p₁.coprime_iff_not_dvd.mpr
        (fun h => m₂ (Nat.mem_primeFactors.mpr ⟨p₁,h,qp.ne'⟩)),Nat.Coprime.prod_right ?_⟩
      intro j hj
      have j₁ := Nat.prime_of_mem_primeFactors (mem_sdiff.mp (ss hj)).1
      exact p₁.coprime_iff_not_dvd.mpr
        (fun h => hp (((Nat.prime_dvd_prime_iff_eq p₁ j₁).mp h).symm ▸ hj))
    rw [major_sift_step d a N p₁ p₂ c,ih ss,prod_insert hp]
    ring

end

section
variable {m q p a N : ℕ} [NeZero m]

/-! ### MajorBoth -/

lemma major_unit_test (r : ZMod m) : r.val.Coprime m ↔
    ∀ j ∈ m.primeFactors, ∀ h : j ∣ m, ZMod.castHom h (ZMod j) r ≠ 0 := by
  have eq (j : ℕ) (h : j ∣ m) :
      ZMod.castHom h (ZMod j) r = 0 ↔ j ∣ r.val := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast (ZMod.castHom h (ZMod j)),ZMod.natCast_zmod_val]
  constructor
  · intro u j hj h t
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨j,Nat.prime_of_mem_primeFactors hj,(eq _ h).mp t,h⟩) u
  · intro u
    by_contra n
    obtain ⟨p,hp,pr,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
    exact u p (Nat.mem_primeFactors.mpr ⟨hp,pm,NeZero.ne _⟩) pm ((eq _ pm).mpr pr)

lemma major_both_test (N : ℕ) (r : ZMod m) :
    r.val.Coprime m ∧ ((N:ZMod m)-r).val.Coprime m ↔
    ∀ j ∈ m.primeFactors, ∀ h : j ∣ m,
      ZMod.castHom h (ZMod j) r ≠ 0 ∧ ZMod.castHom h (ZMod j) r ≠ (N:ZMod j) := by
  rw [major_unit_test,major_unit_test]
  simp only [map_sub,map_natCast,sub_ne_zero,forall_and]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ne_comm

def majorBoth (d : q ∣ m) (a N : ℕ) :=
  (majorLifts d a).filter fun r => r.val.Coprime m ∧ ((N:ZMod m)-r).val.Coprime m

lemma major_sift_exact [NeZero q] (d : q ∣ m) (ha : admissible N q a) :
    majorBoth d a N = majorSift d a N (m.primeFactors \ q.primeFactors) := by
  ext r
  rw [majorBoth,majorSift,mem_filter,mem_filter,major_both_test]
  refine and_congr_right fun hr => ⟨fun w j hj => w j (mem_sdiff.mp hj).1,?_⟩
  intro w j hj h
  by_cases jp : j ∈ q.primeFactors
  · have jq := Nat.dvd_of_mem_primeFactors jp
    have z : ZMod.castHom h (ZMod j) r = a := by
      have e := congrArg (ZMod.castHom jq (ZMod j)) ((major_lift_test d a r).mp hr)
      rw [map_natCast,← RingHom.comp_apply,ZMod.castHom_comp] at e
      exact e
    rw [z]
    have j0 := Nat.prime_of_mem_primeFactors jp
    have l : ¬ j ∣ a := fun u => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨j,j0,u,jq⟩) ha.2.1
    have g : ¬ j ∣ N+q-a := fun u =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨j,j0,u,jq⟩) ha.2.2
    refine ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp l,fun e => g ?_⟩
    have lo : a ≤ N+q := by have := ha.1; omega
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub lo,Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr jq,e,add_zero,sub_self]
  · exact w j (mem_sdiff.mpr ⟨hj,jp⟩) h

theorem major_both_count [NeZero q] (d : q ∣ m) (ha : admissible N q a) (ev : Even N) :
    ((majorBoth d a N).card:ℝ) = admissibleCount N m/admissibleCount N q := by
  rw [eq_div_iff (admissibleCount_pos ev (NeZero.pos q)).ne',major_sift_exact d ha,
    major_sift_product d a N (Subset.refl _),admissibleCount,admissibleCount]
  have t := prod_sdiff (f:=localDensity N) (Nat.primeFactors_mono d (NeZero.ne m))
  rw [← t]
  linear_combination ((∏ j ∈ m.primeFactors \ q.primeFactors, localDensity N j) *
    (∏ j ∈ q.primeFactors, localDensity N j)) * major_lifts_card d a

end

end GoldbachReview
end
