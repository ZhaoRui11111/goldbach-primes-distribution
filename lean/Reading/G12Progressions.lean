import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovMaximal
import G04Statement
import G11Characters

/-! # 12　算术级数上的平均估计

对单列加权 Bombieri–Vinogradov 估计，并处理非互素余类。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace GoldbachReview

section
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
variable {x y : ℝ} {q a N : ℕ}

/-! ### MajorArithmetic -/

lemma tau_ge_one_major (hq : 0 < q) : 1 ≤ tau q := by
  have t : 1 ≤ q.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hq.ne'⟩
  unfold tau
  exact_mod_cast t

/-- The extra divisor-count weight is harmless in the harmonic moment. -/
lemma major_totient_tau (hq : 0 < q) : (q:ℝ) ≤ tau q * q.totient := by
  have h : q ≤ q.divisors.card * q.totient := calc
    _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient := by
      refine sum_le_sum fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hq)
        (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp
  unfold tau
  exact_mod_cast h

lemma major_congruence_count (q : ℕ) (N a : ℕ) :
    ((Icc 1 N).filter fun n => n ≡ a [MOD q]).card ≤ N / q + 1 := by
  let S := (Icc 1 N).filter fun n => n ≡ a [MOD q]
  have inj : Set.InjOn (fun n : ℕ => n / q) (S : Set ℕ) := by
    intro i hi j hj e
    have m : i % q = j % q := ((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2).symm
    change i / q = j / q at e
    have h := Nat.mod_add_div i q
    rw [m,e,Nat.mod_add_div] at h
    exact h.symm
  have sub : S.image (fun n => n / q) ⊆ range (N / q + 1) := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Icc.mp (mem_filter.mp hn).1).2))
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans_eq (card_range _))

lemma major_congruence_real (hq : 0 < q) (h : (q:ℝ) ≤ x)
    (hn : (N:ℝ) ≤ x) (a : ℕ) :
    (((Icc 1 N).filter fun n => n ≡ a [MOD q]).card : ℝ) ≤ 2*x/q := by
  have u : ((N / q:ℕ):ℝ) * q ≤ x := by
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self N q) hn
  refine (Nat.cast_le.mpr (major_congruence_count q N a)).trans ?_
  rw [Nat.cast_add,Nat.cast_one,le_div_iff₀ (by positivity : 0 < (q:ℝ))]
  linarith

lemma major_harmonic (x1 : 1 ≤ x) (N : ℕ) (le : (N:ℝ) ≤ x) (k : ℕ) :
    (∑ n ∈ Icc 1 N, tau n^k/n) ≤ (1+log x)^(2^k:ℕ) := by
  have h := LixiangAnalyticNumberTheory.DivisorProblems.sum_card_divisors_pow_div_le k N
  refine h.trans (pow_le_pow_left₀ (by linarith [log_natCast_nonneg N]) (add_le_add le_rfl ?_) _)
  rcases Nat.eq_zero_or_pos N with e|p
  · simpa [e] using log_nonneg x1
  · exact log_le_log (by positivity) le

end

section
open Finset
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open MeasureTheory
open Filter
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
variable {X : ℝ} {Q f : ℕ}

/-! ### ConductorMultiples -/

lemma reciprocal_multiples (xp : 1 ≤ X) (ux : (Q:ℝ) ≤ X) (fp : 0 < f) :
    (∑ q ∈ Icc 1 Q with f ∣ q, (f:ℝ)/q) ≤ 1+log X := by
  let D := (Icc 1 Q).filter fun q => f ∣ q
  have e : (∑ q ∈ D, (f:ℝ)/q) = ∑ r ∈ Icc 1 (Q/f), (1:ℝ)/r := by
    refine sum_bij (fun q _ => q/f) ?_ ?_ ?_ ?_
    · intro q h
      obtain ⟨t,d⟩ := mem_filter.mp h
      obtain ⟨l,u⟩ := mem_Icc.mp t
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l d) fp,Nat.div_le_div_right u⟩
    · intro q h r k t
      exact (Nat.div_mul_cancel (mem_filter.mp h).2).symm.trans
        ((congrArg (· * f) t).trans (Nat.div_mul_cancel (mem_filter.mp k).2))
    · intro r hr
      obtain ⟨l,u⟩ := mem_Icc.mp hr
      exact ⟨r*f,mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos l fp,(Nat.le_div_iff_mul_le fp).mp u⟩,dvd_mul_left _ _⟩,
        Nat.mul_div_cancel _ fp⟩
    · intro q h
      have a : 0 < q := (mem_Icc.mp (mem_filter.mp h).1).1
      have d := (mem_filter.mp h).2
      have p : 0 < q/f := Nat.div_pos (Nat.le_of_dvd a d) fp
      rw [div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast Nat.div_mul_cancel d
  rw [show (∑ q ∈ Icc 1 Q with f ∣ q, (f:ℝ)/q) = _ from e]
  simpa using major_harmonic xp (Q/f) ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans ux) 0

lemma totient_multiples (xp : 1 ≤ X) (ux : (Q:ℝ) ≤ X) (fp : 0 < f) :
    (∑ q ∈ Icc 1 Q with f ∣ q, (f:ℝ)/q.totient) ≤ 6*(1+log X)^2 := by
  have lp := log_nonneg xp
  refine le_trans ?_ (show 6*(1+log X)*(1+log X) ≤ 6*(1+log X)^2 by ring_nf; exact le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_multiples xp ux fp) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun q h => ?_
  obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp h).1
  have p : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from l)
  have a := (div_totient_le_six_mul_log (show 0 < q from l)).trans
    (show 6*(1+log q) ≤ 6*(1+log X) by
      linarith [log_le_log p ((Nat.cast_le.mpr u).trans ux)])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ f/q))
  have j : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr l
  apply le_of_eq
  field_simp

end

section
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
variable {P B θ b A x : ℝ}

/-! ### MajorRange -/

/-- Upper range for the BV input at any fixed logarithmic precision. -/
theorem major_BV_range (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P) (bp : 0 ≤ B) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x^θ * (log x)^P ∧
      x^θ * (log x)^P ≤ √x / (log x)^B ∧ x^θ * (log x)^P ≤ x := by
  have d : 0 < 1/2-θ := by linarith
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop (P+B) d).bound zero_lt_one] with x hx hl h
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos lp _),
    abs_of_pos (rpow_pos_of_pos xp _),one_mul] at h
  have m : x^θ * (log x)^P ≤ √x / (log x)^B := by
    rw [le_div_iff₀ (by positivity : 0 < (log x)^B),mul_assoc,← rpow_add lp,sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x^θ)).trans_eq ?_
    rw [← rpow_add xp]
    congr 1
    ring
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_rpow hx.le tp) (one_le_rpow hl pp),m,?_⟩
  refine m.trans ((div_le_self (sqrt_nonneg _) (one_le_rpow hl bp)).trans ?_)
  rw [sqrt_eq_rpow]
  exact rpow_le_self_of_one_le hx.le (by norm_num)

/-- A weighted square-mean reduction for an arbitrary nonnegative discrepancy. -/
lemma major_Cauchy (S : Finset ℕ) (E : ℕ → ℝ) (p : ∀ q ∈ S, 0 ≤ E q) (b : ℝ) :
    (∑ q ∈ S, tau q^b * E q)^2 ≤
    (∑ q ∈ S, (tau q^b)^2 * E q) * ∑ q ∈ S, E q := by
  have t := sum_mul_sq_le_sq_mul_sq S (fun q => tau q^b*√(E q)) (fun q => √(E q))
  have u : (∑ q ∈ S, (tau q^b*√(E q))*√(E q)) = ∑ q ∈ S, tau q^b * E q :=
    sum_congr rfl fun q h => by rw [mul_assoc,← sq,sq_sqrt (p q h)]
  have v : (∑ q ∈ S, (tau q^b*√(E q))^2) = ∑ q ∈ S, (tau q^b)^2 * E q :=
    sum_congr rfl fun q h => by rw [mul_pow,sq_sqrt (p q h)]
  have w : (∑ q ∈ S, √(E q)^2) = ∑ q ∈ S, E q :=
    sum_congr rfl fun q h => sq_sqrt (p q h)
  rw [u,v,w] at t
  exact t

def majorLoss (k : ℕ) (x : ℝ) := 3*log x * (1+log x)^(2^k:ℕ)

lemma majorLoss_bound (k : ℕ) : LogBound (majorLoss k) :=
  ((LogBound.const (by norm_num : (0:ℝ) ≤ 3)).mul LogBound.lg).mul
    (((LogBound.const zero_le_one).add LogBound.lg).pow (2^k))

lemma major_tau_square {k q : ℕ} (p : 0 < q) (bk : 2*b+1 ≤ k) :
    (tau q^b)^2 * tau q ≤ tau q^k := by
  have u := tau_ge_one_major p
  have t : 0 < tau q := by linarith
  rw [← rpow_mul_natCast t.le,← rpow_add_one t.ne',← rpow_natCast (tau q) k]
  exact rpow_le_rpow_of_exponent_le u (by push_cast; linarith)

lemma major_high_moment {N k : ℕ} (x1 : 1 ≤ x) (lg : 1 ≤ log x)
    (nx : (N:ℝ) ≤ x) (E : ℕ → ℝ)
    (trivial : ∀ q ∈ Icc 1 N, E q ≤ 3*log x*x*tau q/q)
    (bk : 2*b+1 ≤ k) :
    (∑ q ∈ Icc 1 N, (tau q^b)^2 * E q) ≤ x * majorLoss k x := by
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  calc
    _ ≤ ∑ q ∈ Icc 1 N, (3*log x*x) * (tau q^k/q) := by
      refine sum_le_sum fun q h => ?_
      have p : 0 < q := (mem_Icc.mp h).1
      refine (mul_le_mul_of_nonneg_left (trivial q h) (sq_nonneg _)).trans ?_
      rw [← mul_div_assoc,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (major_tau_square p bk) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (major_harmonic x1 N nx k) (by positivity :
        0 ≤ 3*log x*x)).trans_eq ?_
      unfold majorLoss
      ring

lemma major_weighted_transfer {N k : ℕ} {C : ℝ} (x1 : 1 ≤ x) (lg : 1 ≤ log x)
    (nx : (N:ℝ) ≤ x) (E : ℕ → ℝ) (ep : ∀ q ∈ Icc 1 N, 0 ≤ E q)
    (trivial : ∀ q ∈ Icc 1 N, E q ≤ 3*log x*x*tau q/q)
    (bk : 2*b+1 ≤ k) (loss : majorLoss k x ≤ log x^C)
    (mass : (∑ q ∈ Icc 1 N, E q) ≤ x/log x^(C+2*A)) :
    (∑ q ∈ Icc 1 N, tau q^b * E q) ≤ x/log x^A := by
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  have lo := (major_high_moment x1 lg nx E trivial bk).trans (mul_le_mul_of_nonneg_left loss xp.le)
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ x/log x^A)
  refine (major_Cauchy (Icc 1 N) E ep b).trans ((mul_le_mul lo mass
    (sum_nonneg ep) (by positivity)).trans_eq ?_)
  rw [rpow_add lp, mul_comm 2 A, rpow_mul lp.le, rpow_two]
  field_simp

end

section
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
open LixiangAnalyticNumberTheory.PrimeDistribution
variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

/-! ### MajorDiscrepancy -/

lemma major_delta_nonneg (xp : 0 ≤ x) (hq : 1 ≤ q) :
    0 ≤ maximalPsiAPError x q :=
  (maxPsiAPError_nonneg 0 q).trans (maxPsiAPError_le_maximalPsiAPError le_rfl xp hq)

lemma major_psi_bound (yp : 0 ≤ y) (yx : y ≤ x) (hq : 1 ≤ q) (qx : (q:ℝ) ≤ x)
    (a : ℕ) : psiAP y q a ≤ 2*x/q * log x := by
  let S := (Icc 1 ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])
  have x1 : 1 ≤ x := (show (1:ℝ) ≤ q by exact_mod_cast hq).trans qx
  calc
    _ ≤ ∑ _n ∈ S, log x := by
      refine sum_le_sum fun n hn => ArithmeticFunction.vonMangoldt_le_log.trans ?_
      obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hn).1
      exact log_le_log (by positivity)
        ((Nat.cast_le.mpr u).trans ((Nat.floor_le yp).trans yx))
    _ = (S.card:ℝ) * log x := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (major_congruence_real hq qx ((Nat.floor_le yp).trans yx) a) (log_nonneg x1)

lemma major_main_bound (yp : 0 ≤ y) (yx : y ≤ x) (hq : 1 ≤ q) :
    y/q.totient ≤ x*tau q/q := by
  have tp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_div_iff₀ tp (by positivity : 0 < (q:ℝ)),mul_assoc]
  exact mul_le_mul yx (major_totient_tau hq) (by positivity) (yp.trans yx)

theorem major_delta_trivial (lg : 1 ≤ log x) (hq : 1 ≤ q) (qx : (q:ℝ) ≤ x) :
    maximalPsiAPError x q ≤ 3*log x*x*tau q/q := by
  have x1 : (1:ℝ) ≤ x := (show (1:ℝ) ≤ q by exact_mod_cast hq).trans qx
  have xp : 0 < x := by linarith
  have p := tau_ge_one_major hq
  have lp := log_nonneg x1
  unfold maximalPsiAPError
  apply csSup_le ((Set.nonempty_Icc.mpr xp.le).image _)
  rintro z ⟨y,⟨yp,yx⟩,rfl⟩
  change maxPsiAPError y q ≤ _
  rw [maxPsiAPError,dite_eq_left hq,sup'_le_iff]
  intro a _
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (psiAP_nonneg _ _ _),abs_of_nonneg (by positivity : 0 ≤ y/q.totient)]
  refine (add_le_add (major_psi_bound yp yx hq qx a) (major_main_bound yp yx hq)).trans ?_
  calc
    _ ≤ 2*x/q*log x*tau q + x*tau q/q*log x :=
      add_le_add (le_mul_of_one_le_right (by positivity) p)
        (le_mul_of_one_le_right (by have := zero_le_one.trans p; positivity) lg)
    _ = _ := by ring

theorem major_delta_BV (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∑ q ∈ Icc 1 ⌊x^θ*(log x)^P⌋₊, maximalPsiAPError x q ≤ x/log x^A := by
  obtain ⟨B,bp,C,cp,h⟩ := bombieriVinogradov_maximal (A+1)
  filter_upwards [major_BV_range tp tu pp bp,eventually_ge_atTop 2,
    tendsto_log_atTop.eventually (eventually_ge_atTop C)] with x r hx t
  have lp := cp.trans_le t
  refine (h hx r.1 r.2.1).trans ?_
  rw [rpow_add_one lp.ne']
  calc
    _ ≤ log x*x/(log x^A*log x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right t (by linarith)) (by positivity)
    _ = _ := by field_simp

/-! ### MajorWeighted -/

/-- Arbitrary real powers of tau, all moduli, and all real prefixes. -/
theorem major_BV_weighted (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P) (b A : ℝ) :
    ∀ᶠ x : ℝ in atTop, (∑ q ∈ Icc 1 ⌊x^θ*(log x)^P⌋₊,
      tau q^b * maximalPsiAPError x q) ≤ x/log x^A := by
  let k := ⌈2*b+1⌉₊
  obtain ⟨C,_,h⟩ := majorLoss_bound k
  filter_upwards [major_BV_range tp tu pp (B:=0) le_rfl,eventually_ge_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),h,
    major_delta_BV tp tu pp (C+2*A)] with x r x1 lg u t
  have n : (⌊x^θ*(log x)^P⌋₊:ℝ) ≤ x :=
    (Nat.floor_le (zero_le_one.trans r.1)).trans r.2.2
  refine major_weighted_transfer x1 lg n (maximalPsiAPError x) ?_ ?_
    (Nat.le_ceil (2*b+1)) u.2 t
  · intro q hq
    exact major_delta_nonneg (zero_le_one.trans x1) (mem_Icc.mp hq).1
  · intro q hq
    exact major_delta_trivial lg (mem_Icc.mp hq).1 ((Nat.cast_le.mpr (mem_Icc.mp hq).2).trans n)

lemma major_total_sub {Q R : ℝ} (p : Q ≤ R) (xp : 0 ≤ x) (b : ℝ) :
    (∑ q ∈ Icc 1 ⌊Q⌋₊, tau q^b * maximalPsiAPError x q) ≤
    ∑ q ∈ Icc 1 ⌊R⌋₊, tau q^b * maximalPsiAPError x q := by
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono p)) ?_
  intro q hq _
  have u := (mem_Icc.mp hq).1
  exact mul_nonneg (rpow_nonneg (zero_le_one.trans (tau_ge_one_major u)) _)
    (major_delta_nonneg xp u)

def majorDelta (X : ℝ) (q : ℕ) := maximalPsiAPError (2*X) q

theorem major_BV_total (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P) (b : ℝ) (ap : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, (∑ q ∈ Icc 1 ⌊X^θ*(log X)^P⌋₊,
      tau q^b * majorDelta X q) ≤ X/log X^A := by
  have grow : Tendsto (fun X : ℝ => 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [grow.eventually (major_BV_weighted tp tu pp b (A+1)),
    eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
    with X h x1 lg
  have xp : 0 < X := by linarith
  have x2 : X ≤ 2*X := by linarith
  have l := log_le_log xp x2
  have lp : 0 < log X := by linarith
  have lq : 0 < log (2*X) := lp.trans_le l
  have sub : X^θ*(log X)^P ≤ (2*X)^θ*(log (2*X))^P :=
    mul_le_mul (rpow_le_rpow xp.le x2 tp) (rpow_le_rpow lp.le l pp)
      (by positivity) (by positivity)
  refine ((major_total_sub sub (by positivity : 0 ≤ 2*X) b).trans h).trans ?_
  rw [rpow_add_one lq.ne',div_le_div_iff₀ (by positivity) (by positivity)]
  exact (show 2*X*log X^A = X*(log X^A*2) by ring).le.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (rpow_le_rpow lp.le l ap) (lg.trans l)
      (by norm_num) (by positivity)) xp.le)

lemma major_BV_subsum (xp : 0 < X) (bp : 0 ≤ b)
    (sp : 1 ≤ s) (su : (s:ℝ) ≤ (log X)^P) (θ : ℝ) :
    (∑ q ∈ moduli X θ, tau q^b * majorDelta X (q*s)) ≤
    ∑ l ∈ Icc 1 ⌊X^θ*(log X)^P⌋₊, tau l^b * majorDelta X l := by
  let S := moduli X θ
  let f := fun q : ℕ => q*s
  let g := fun l => tau l^b * majorDelta X l
  have sub : S.image f ⊆ Icc 1 ⌊X^θ*(log X)^P⌋₊ := by
    intro l hl
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
    obtain ⟨p,t⟩ := mem_Icc.mp hq
    refine mem_Icc.mpr ⟨Nat.mul_pos p sp,Nat.le_floor ?_⟩
    dsimp [f]
    rw [Nat.cast_mul]
    exact mul_le_mul ((Nat.cast_le.mpr t).trans (Nat.floor_le (by positivity))) su
      (Nat.cast_nonneg _) (by positivity)
  have inj : Set.InjOn f S := fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right sp e
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=g) sub ?_)
  · rw [sum_image inj]
    refine sum_le_sum fun q hq => ?_
    have p := (mem_Icc.mp hq).1
    have e : 0 < q*s := Nat.mul_pos p sp
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (zero_le_one.trans (tau_ge_one_major p))
        (tau_mono (Nat.dvd_mul_right _ _) e) bp)
      (major_delta_nonneg (by positivity : 0 ≤ 2*X) e)
  · intro q hq _
    have p := (mem_Icc.mp hq).1
    exact mul_nonneg (rpow_nonneg (zero_le_one.trans (tau_ge_one_major p)) _)
      (major_delta_nonneg (by positivity : 0 ≤ 2*X) p)

/-- Weighted maximal BV on each fixed multiple, uniform in the multiplier
    up to an arbitrary fixed logarithmic power. Both A and P are independent. -/
theorem major_BV_fixed (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P)
    (bp : 0 ≤ b) (ap : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ (log X)^P →
      (∑ q ∈ moduli X θ, tau q^b * majorDelta X (q*s)) ≤ X/log X^A := by
  filter_upwards [major_BV_total tp tu pp b ap,eventually_gt_atTop 1] with X h x1
  intro s sp su
  exact (major_BV_subsum (by linarith) bp sp su θ).trans h

/-! ### MajorPrefixes -/

lemma major_prefix_closed (yp : 0 ≤ y) (hy : y ≤ 2*X) (hq : 1 ≤ q)
    (a0 : a.Coprime q) : |psiAP y q a - y/q.totient| ≤ majorDelta X q :=
  (abs_psiAP_sub_le_maxPsiAPError y hq a0).trans (maxPsiAPError_le_maximalPsiAPError yp hy hq)

/-! ### MajorNonunit -/

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

def majorColumn (x β : ℝ) (q a : ℕ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊ with n ≡ a [MOD q], (Λ n:ℂ) * e (β*n)

def majorDensity (q a : ℕ) : ℂ := if a.Coprime q then (q.totient:ℂ)⁻¹ else 0

def majorModel (x β : ℝ) (q a : ℕ) :=
  majorDensity q a * ∫ t in (0:ℝ)..x, e (β*t)

lemma major_column_norm (x β : ℝ) (q a : ℕ) : ‖majorColumn x β q a‖ ≤ psiAP x q a := by
  refine norm_sum_le_of_le _ fun n _ => ?_
  rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- In a single non-unit residue class, all nonzero terms are powers
    of the same prime. The resulting bound does not depend on q. -/
theorem major_psi_nonunit (x1 : 1 ≤ x) (ha : ¬ a.Coprime q) : psiAP x q a ≤ log x := by
  obtain ⟨p,hp,pa,pq⟩ := Nat.Prime.not_coprime_iff_dvd.mp ha
  let S := (Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q])
  let U := S.filter fun n => Λ n ≠ 0
  let M := p^Nat.log p ⌊x⌋₊
  have sub : U ⊆ M.divisors := by
    intro n hn
    obtain ⟨m,nz⟩ := mem_filter.mp hn
    obtain ⟨l,e⟩ := mem_filter.mp m
    have u := (mem_Icc.mp l).2
    have pn : p ∣ n := (e.dvd_iff pq).mpr pa
    obtain ⟨r,k,rp,_,rfl⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp nz)
    have eq : p = r := (Nat.prime_dvd_prime_iff_eq hp rp).mp (hp.dvd_of_dvd_pow pn)
    subst r
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt u),
      pow_ne_zero _ hp.ne_zero⟩
  have mx : M ≤ ⌊x⌋₊ := Nat.pow_log_le_self _ (Nat.ne_of_gt ((Nat.one_le_floor_iff x).mpr x1))
  calc
    _ = ∑ n ∈ U, Λ n := (sum_filter_of_ne (s:=S) (fun _ _ nz => nz)).symm
    _ ≤ ∑ n ∈ M.divisors, Λ n :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = log M := ArithmeticFunction.vonMangoldt_sum
    _ ≤ _ := by
      have u : 0 < M := pow_pos hp.pos _
      exact log_le_log (by positivity)
        ((Nat.cast_le.mpr mx).trans (Nat.floor_le (zero_le_one.trans x1)))

lemma major_column_nonunit (x1 : 1 ≤ x) (ha : ¬ a.Coprime q) (β : ℝ) :
    ‖majorColumn x β q a - majorModel x β q a‖ ≤ log x := by
  rw [majorModel,majorDensity,ite_eq_right ha,zero_mul,sub_zero]
  exact (major_column_norm _ _ _ _).trans (major_psi_nonunit x1 ha)

end

section
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
open LixiangAnalyticNumberTheory.PrimeDistribution
variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

/-! ### MajorAbel -/

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

open LixiangAnalyticNumberTheory.AnalyticTools.Summation

def majorSeq (q a n : ℕ) : ℂ := if n ≡ a [MOD q] then (Λ n:ℂ) else 0

lemma major_prefix_cast (q a : ℕ) (y : ℝ) :
    (∑ n ∈ Icc 1 ⌊y⌋₊, majorSeq q a n) = (psiAP y q a:ℂ) := by
  rw [psiAP,Complex.ofReal_sum,sum_filter]
  rfl

def majorWave (β y : ℝ) := e (β*y)

lemma major_wave_cont (β : ℝ) : Continuous (majorWave β) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_e_mul β t).continuousAt

lemma major_wave_deriv (β y : ℝ) :
    deriv (majorWave β) y = 2*π*β*Complex.I*majorWave β y :=
  (hasDerivAt_e_mul β y).deriv

lemma major_wave_deriv_cont (β : ℝ) : Continuous (deriv (majorWave β)) := by
  rw [funext (major_wave_deriv β)]
  exact continuous_const.mul (major_wave_cont β)

lemma major_wave_deriv_norm (β y : ℝ) : ‖deriv (majorWave β) y‖ = 2*π*|β| := by
  simp [major_wave_deriv,majorWave,abs_of_pos pi_pos]

lemma major_abel (xp : 0 ≤ x) (β : ℝ) (q a : ℕ) :
    majorColumn x β q a = (psiAP x q a:ℂ)*majorWave β x -
      ∫ t in (0:ℝ)..x, (psiAP t q a:ℂ)*deriv (majorWave β) t := by
  have m := abel_summation_Ioc_one (majorSeq q a) le_rfl xp
    (f:=majorWave β) (fun t _ => (hasDerivAt_e_mul β t).differentiableAt)
    (major_wave_deriv_cont β).continuousOn
  rw [Nat.floor_zero,← Icc_add_one_left_eq_Ioc,zero_add,Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1),
    sum_empty,zero_mul,sub_zero] at m
  simp only [major_prefix_cast] at m
  refine Eq.trans ?_ m
  simp only [majorColumn,sum_filter,majorSeq,ite_mul,zero_mul,majorWave]

lemma major_prefix_int (xp : 0 ≤ x) (β : ℝ) (q a : ℕ) :
    IntervalIntegrable (fun t => (psiAP t q a:ℂ)*deriv (majorWave β) t) volume 0 x := by
  have h := integrableOn_mul_sum_Icc (majorSeq q a) (m:=1) (le_refl (0:ℝ))
    (b:=x) (major_wave_deriv_cont β).continuousOn.integrableOn_Icc
  simp only [major_prefix_cast,mul_comm (deriv (majorWave β) _)] at h
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le xp).mpr h

lemma major_continuous_abel (x β : ℝ) (D : ℂ) :
    D * (∫ t in (0:ℝ)..x, majorWave β t) = D*x*majorWave β x -
      ∫ t in (0:ℝ)..x, D*t*deriv (majorWave β) t := by
  have m := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=x)
    (u:=fun t => D*(t:ℂ)) (u':=fun _ => D) (v:=majorWave β) (v':=deriv (majorWave β))
    (fun t _ => by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul D)
    (fun t _ => (hasDerivAt_e_mul β t).differentiableAt.hasDerivAt)
    (continuous_const.intervalIntegrable _ _) ((major_wave_deriv_cont β).intervalIntegrable _ _)
  rw [Complex.ofReal_zero,mul_zero,zero_mul,sub_zero,intervalIntegral.integral_const_mul] at m
  linear_combination m

end

section
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
open LixiangAnalyticNumberTheory.PrimeDistribution
variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

/-! ### MajorColumn -/

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

lemma major_unit_prefix (yp : 0 ≤ y) (yx : y ≤ 2*X) (hq : 1 ≤ q) (ha : a.Coprime q) :
    ‖(psiAP y q a:ℂ) - majorDensity q a*y‖ ≤ majorDelta X q := by
  have m := major_prefix_closed yp yx hq ha
  rw [majorDensity,ite_eq_left ha,inv_mul_eq_div]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact m

lemma major_unit_identity (xp : 0 ≤ x) (β : ℝ) (q a : ℕ) :
    majorColumn x β q a - majorModel x β q a =
      ((psiAP x q a:ℂ) - majorDensity q a*x)*majorWave β x -
      ∫ t in (0:ℝ)..x, ((psiAP t q a:ℂ)-majorDensity q a*t)*deriv (majorWave β) t := by
  have u := major_abel xp β q a
  have v : majorModel x β q a = _ := major_continuous_abel x β (majorDensity q a)
  have k : Continuous (fun t : ℝ => majorDensity q a*(t:ℂ)*deriv (majorWave β) t) :=
    (continuous_const.mul Complex.continuous_ofReal).mul (major_wave_deriv_cont β)
  rw [u,v]
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (major_prefix_int xp β q a) (k.intervalIntegrable _ _)]
  ring

theorem major_unit_column (xp : 0 < X) (hq : 1 ≤ q) (ha : a.Coprime q) (β : ℝ) :
    ‖majorColumn (2*X) β q a - majorModel (2*X) β q a‖ ≤
      (1+4*π*X*|β|)*majorDelta X q := by
  have p : 0 ≤ 2*X := by positivity
  rw [major_unit_identity p]
  refine (norm_sub_le ..).trans ?_
  have u : ∀ t ∈ Set.uIoc 0 (2*X),
      ‖((psiAP t q a:ℂ)-majorDensity q a*t)*deriv (majorWave β) t‖ ≤
      majorDelta X q*(2*π*|β|) := by
    rw [Set.uIoc_of_le p]
    intro t ht
    rw [norm_mul,major_wave_deriv_norm]
    exact mul_le_mul_of_nonneg_right (major_unit_prefix ht.1.le ht.2 hq ha) (by positivity)
  have v := intervalIntegral.norm_integral_le_of_norm_le_const u
  rw [sub_zero,abs_of_nonneg p] at v
  rw [norm_mul,majorWave,norm_e,mul_one]
  refine (add_le_add (major_unit_prefix p le_rfl hq ha) v).trans_eq ?_
  ring

def majorCost (X T : ℝ) (m : ℕ) := (1+8*π*T)*majorDelta X m + log (2*X)

/-- Uniform one-column replacement on both beta and beta+t,
    including non-unit residue classes. -/
theorem major_column_bound (x1 : 1 ≤ X) (hq : 1 ≤ q) (a : ℕ)
    (offset : |β| ≤ 2*T/X) :
    ‖majorColumn (2*X) β q a - majorModel (2*X) β q a‖ ≤ majorCost X T q := by
  have xp : 0 < X := by linarith
  have m := (le_div_iff₀ xp).mp offset
  have tp : 0 ≤ T := by nlinarith [abs_nonneg β]
  have dp : 0 ≤ majorDelta X q := major_delta_nonneg (by positivity) hq
  unfold majorCost
  by_cases ha : a.Coprime q
  · refine (major_unit_column xp hq ha β).trans (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right ?_ dp) (log_nonneg (by linarith)))
    linarith [mul_le_mul_of_nonneg_left m pi_pos.le]
  · exact (major_column_nonunit (by linarith) ha β).trans (le_add_of_nonneg_left (by positivity))

end

section
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
open LixiangAnalyticNumberTheory.PrimeDistribution
variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

/-! ### MajorCost -/

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

lemma major_weight_sum (x1 : 1 ≤ X) (tu : θ < 1/2) (b : ℝ) :
    (∑ q ∈ moduli X θ, tau q^b) ≤ X^θ * (1+log X)^(2^⌈b⌉₊:ℕ) := by
  have xp : 0 < X := by linarith
  have le : (⌊X^θ⌋₊:ℝ) ≤ X^θ := Nat.floor_le (by positivity)
  have n := le.trans (rpow_le_self_of_one_le x1 (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (major_harmonic x1 _ n ⌈b⌉₊)
    (by positivity : 0 ≤ X^θ))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨p,u⟩ := mem_Icc.mp hq
  have t := tau_ge_one_major p
  have qp : 0 < (q:ℝ) := by exact_mod_cast p
  have h : tau q^b ≤ tau q^⌈b⌉₊ := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le t (Nat.le_ceil b)
  rw [← mul_div_assoc,le_div_iff₀ qp,mul_comm (X^θ)]
  exact mul_le_mul h ((Nat.cast_le.mpr u).trans le) qp.le
    (pow_nonneg (zero_le_one.trans t) _)

lemma major_log_saving (tu : θ < 1/2) (C A : ℝ) :
    ∀ᶠ X : ℝ in atTop, X^θ * log X^C ≤ X/log X^A := by
  have d : 0 < 1-θ := by linarith
  filter_upwards [eventually_gt_atTop 1,
    (isLittleO_log_rpow_rpow_atTop (C+A) d).bound zero_lt_one] with X x h
  have lp := log_pos x
  have xp : 0 < X := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos lp _),
    abs_of_pos (rpow_pos_of_pos xp _),one_mul] at h
  rw [le_div_iff₀ (by positivity : 0 < log X^A),mul_assoc,← rpow_add lp]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ X^θ)).trans_eq ?_
  rw [← rpow_add xp,show θ+(1-θ) = 1 by ring,rpow_one]

theorem major_weight_log (tu : θ < 1/2) (b A : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      (∑ q ∈ moduli X θ, tau q^b * log (2*X)) ≤ X/log X^A := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  obtain ⟨C,_,h⟩ := (l.pow (2^⌈b⌉₊)).mul LogBound.twice
  filter_upwards [h,eventually_ge_atTop 1,major_log_saving tu C A] with X m x1 t
  have xp : 0 < X := by linarith
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (major_weight_sum x1 tu b)
    (log_nonneg (by linarith : 1 ≤ 2*X))).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left m.2 (by positivity : 0 ≤ X^θ)).trans t

/-- Everything on the RHS is explicit. The bound is simultaneous for
    every s and does not depend on the residue, phase, or chosen lift. -/
theorem major_cost_weighted (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P)
    (bp : 0 ≤ b) (ap : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ (log X)^P →
      (∑ q ∈ moduli X θ, tau q^b * majorCost X ((log X)^P) (q*s)) ≤ X/log X^A := by
  have l := (LogBound.const zero_le_one).add ((LogBound.const
    (by positivity : 0 ≤ 8*π)).mul (LogBound.lg.rpow pp))
  obtain ⟨C,cp,h⟩ := l
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    h,major_BV_fixed tp tu pp bp (by positivity : 0 ≤ C+(A+1)),
    major_weight_log tu b (A+1)] with X x lg u m t
  intro s sp su
  have xp : 0 < X := by linarith
  have lp := log_pos x
  unfold majorCost
  simp only [mul_add,mul_left_comm (tau _^b) (1+8*π*log X^P),sum_add_distrib,← mul_sum]
  have v := mul_le_mul_of_nonneg_left (m s sp su) u.1
  refine (add_le_add (v.trans (mul_le_mul_of_nonneg_right u.2 (by positivity))) t).trans ?_
  rw [rpow_add lp, rpow_add_one lp.ne']
  field_simp
  nlinarith

end

section
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
open LixiangAnalyticNumberTheory.PrimeDistribution
variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

/-! ### MajorLifts -/

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

variable {m : ℕ} [NeZero q] [NeZero m]

def majorLifts (d : q ∣ m) (a : ℕ) : Finset (ZMod m) :=
  univ.filter fun r => ZMod.castHom d (ZMod q) r = (a:ZMod q)

omit [NeZero q] in
lemma major_lift_test (d : q ∣ m) (a : ℕ) (r : ZMod m) :
    r ∈ majorLifts d a ↔ ZMod.castHom d (ZMod q) r = (a:ZMod q) := by
  simp only [majorLifts,mem_filter,mem_univ,true_and]

omit [NeZero q] in
lemma major_unit_image (d : q ∣ m) (ha : a.Coprime q) :
    ((majorLifts d a).filter fun r => r.val.Coprime m) =
      (unitFibre d (ZMod.unitOfCoprime a ha)).image (fun r : (ZMod m)ˣ => (r:ZMod m)) := by
  ext r
  constructor
  · intro h
    obtain ⟨t,hp⟩ := mem_filter.mp h
    refine mem_image.mpr ⟨ZMod.unitOfCoprime r.val hp,?_,by simp⟩
    refine mem_filter.mpr ⟨mem_univ _,Units.ext ?_⟩
    rw [ZMod.unitsMap_val,ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val,ZMod.coe_unitOfCoprime]
    exact (major_lift_test d a r).mp t
  · intro h
    obtain ⟨u,t,rfl⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨(major_lift_test d a _).mpr ?_,?_⟩
    · rw [ZMod.castHom_apply,← ZMod.unitsMap_val d,(mem_filter.mp t).2,ZMod.coe_unitOfCoprime]
    · rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
      exact u.isUnit

theorem major_partner_mass (d : q ∣ m) (a N : ℕ) (x : ℝ) :
    (∑ r ∈ majorLifts d a, psiAP x m ((N:ZMod m)-r).val) =
      psiAP x q ((N:ZMod q)-a).val := by
  simp only [psiAP,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have e (r : ZMod m) :
      n ≡ ((N:ZMod m)-r).val [MOD m] ↔ (N:ZMod m) - n = r := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    constructor <;> intro h <;> linear_combination -h
  have u : (N:ZMod m)-n ∈ majorLifts d a ↔ n ≡ ((N:ZMod q)-a).val [MOD q] := by
    rw [major_lift_test,map_sub,map_natCast,map_natCast,← ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_zmod_val]
    constructor <;> intro h <;> linear_combination -h
  simp only [e]
  rw [sum_ite_eq]
  simp only [u]

end

end GoldbachReview
end
