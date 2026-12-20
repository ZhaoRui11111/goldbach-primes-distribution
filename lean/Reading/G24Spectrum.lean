import G23Reduction
import Mathlib.Analysis.Fourier.AddCircle

/-! # 24　自相关的频谱

分离零频、中频和远尾，明确式 (2) 只剩下的衰减条件。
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
variable {X G B σ ρ ε θ : ℝ} {U : ℝ → ℝ}

/-! ### MinorBessel -/

def minorCoeff (U : ℝ → ℝ) (k : ℤ) :=
  ∫ x in shiftDomain, (U x:ℂ) * e (-((k:ℝ)*x))

lemma minorCoeff_inner (hi : IntegrableOn U shiftDomain)
    (S : Finset ℤ) (c : ℤ → ℂ) :
    (∫ x in shiftDomain, (U x:ℂ) * conj (harmonicSum S id c x)) =
      ∑ k ∈ S, minorCoeff U k * conj (c k) := by
  have h : IntegrableOn (fun x => (U x:ℂ)) (Set.Icc (0:ℝ) 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr (Integrable.ofReal hi)
  have a (k : ℤ) : IntegrableOn (fun x => (U x:ℂ) * e (-((k:ℝ)*x)) * conj (c k)) shiftDomain :=
    ((h.mul_continuousOn (show ContinuousOn (fun x : ℝ => e (-((k:ℝ)*x))) (Set.Icc 0 1) by
      unfold e; fun_prop) isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).mul_const _
  simp only [minorCoeff,← integral_mul_const]
  rw [← integral_finsetSum _ (fun k _ => a k)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [harmonicSum,map_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul,← Complex.star_def,← e_neg,id_eq]
  ring

theorem minor_bessel (hi : IntegrableOn U shiftDomain)
    (sq : IntegrableOn (fun x => U x ^ 2) shiftDomain) (S : Finset ℤ) :
    ∑ k ∈ S, ‖minorCoeff U k‖^2 ≤ ∫ x in shiftDomain, U x^2 := by
  let c := minorCoeff U
  let f := harmonicSum S id c
  have h : Continuous f := by unfold f harmonicSum e; fun_prop
  have p : IntegrableOn (fun x => ‖f x‖^2) shiftDomain :=
    (h.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have eq : (∫ x in shiftDomain, ‖f x‖^2) = ∑ k ∈ S, ‖c k‖^2 := by
    simpa only [shiftDomain,zero_add,intervalIntegral.integral_of_le zero_le_one]
      using harmonic_parseval S Function.injective_id c 0
  have v : (∫ x in shiftDomain, (U x:ℂ) * conj (f x)) =
      ((∑ k ∈ S, ‖c k‖^2 : ℝ):ℂ) := by
    rw [minorCoeff_inner hi,Complex.ofReal_sum]
    exact sum_congr rfl fun k _ => by rw [show minorCoeff U k = c k from rfl,
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have a : ‖∫ x in shiftDomain, (U x:ℂ) * conj (f x)‖ ≤
      ∫ x in shiftDomain, (U x ^ 2 + ‖f x‖^2) / 2 := by
    refine norm_integral_le_of_norm_le ((sq.add p).div_const 2)
      (Eventually.of_forall fun x => ?_)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    nlinarith only [sq_nonneg (|U x| - ‖f x‖),sq_abs (U x)]
  rw [v,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),integral_div,
    integral_add sq p,eq] at a
  change ∑ k ∈ S, ‖c k‖^2 ≤ _
  linarith

/-! ### MinorDivisors -/

/-- The Fourier weight after summing over all numerators, including
    the zero frequency where every positive denominator divides zero. -/
def minorDivisor (X θ : ℝ) (k : ℤ) :=
  ∑ d ∈ moduli X θ with d ∣ k.natAbs, (d:ℝ)/tau d

lemma minor_divisor_nn (X θ : ℝ) (k : ℤ) : 0 ≤ minorDivisor X θ k :=
  sum_nonneg fun _ _ => by unfold tau; positivity

lemma minor_divisor_count (xp : 0 < X) (θ : ℝ) (k : ℤ) :
    minorDivisor X θ k ≤ ((moduli X θ).filter (· ∣ k.natAbs)).card * X^θ := by
  refine (sum_le_card_nsmul _ _ _ (fun d hd => ?_)).trans_eq (nsmul_eq_mul ..)
  obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hd).1
  exact (div_le_self (Nat.cast_nonneg _) (tau_ge_one_major l)).trans
    ((Nat.cast_le.mpr u).trans (Nat.floor_le (by positivity)))

lemma minor_divisor_zero (xp : 0 < X) (θ : ℝ) : minorDivisor X θ 0 ≤ (X^θ)^2 := by
  rw [sq]
  refine (minor_divisor_count xp θ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
  rw [moduli,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

lemma minor_divisor_middle (ep : 0 < ε) (θ : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℤ, k ≠ 0 → (k.natAbs:ℝ) ≤ X^(40:ℕ) →
      minorDivisor X θ k ≤ X^(θ+ε) := by
  filter_upwards [eventually_gt_atTop 0,tau_polynomial ep (by norm_num : (0:ℝ)<40)]
    with X xp h
  intro k kn ku
  have s : (moduli X θ).filter (· ∣ k.natAbs) ⊆ k.natAbs.divisors := by
    exact fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,
      Int.natAbs_ne_zero.mpr kn⟩
  rw [rpow_add xp,mul_comm]
  refine (minor_divisor_count xp θ k).trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card s)).trans (h _ ?_)) (by positivity))
  norm_cast

/-! ### MinorSpectrum -/

def minorEnergy (X θ : ℝ) (U : ℝ → ℝ) (k : ℤ) :=
  X * (‖minorCoeff U k‖^2 * minorDivisor X θ k)

lemma circleR_integrable (X G B σ : ℝ) : IntegrableOn (circleR X G B σ) shiftDomain := by
  have h : IntegrableOn (primeSquare X) shiftDomain :=
    (primeSquare_cont _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine Integrable.mono' h (circleR_measurable ..).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (circleR_nonneg X G B σ x)).le.trans (min_le_left _ _)

lemma minor_dc (xp : 1 ≤ X) (θ G B σ : ℝ) :
    minorEnergy X θ (circleR X G B σ) 0 ≤ 64*log (2*X)^4 * X^(2*θ-1) := by
  have h := zero_lt_one.trans_le xp
  let R := circleR X G B σ
  have z : ‖minorCoeff R 0‖ ≤ 8*log (2*X)^2/X := by
    have p : IntegrableOn (primeSquare X) shiftDomain :=
      (primeSquare_cont _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine (norm_integral_le_of_norm_le p (Eventually.of_forall fun x => ?_)).trans
      ((le_div_iff₀ h).mpr (by rw [mul_comm]; exact primeSquare_mass xp))
    rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (circleR_nonneg ..)]
    exact min_le_left _ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) z 2) (minor_divisor_zero h θ)
    (minor_divisor_nn ..) (by positivity)) h.le).trans_eq ?_
  rw [rpow_sub h,rpow_one,mul_comm 2 θ,rpow_mul h.le,rpow_two]
  field_simp
  ring

lemma minor_mid (ep : 0 < ε) (θ : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (G B σ ρ : ℝ), ∀ S : Finset ℤ,
    (∀ k ∈ S, k ≠ 0 ∧ (k.natAbs:ℝ) ≤ X^(40:ℕ)) →
    X * (∫ x in shiftDomain, circleR X G B σ x ^ 2) ≤ X^(-ρ+ε) →
    IntegrableOn (fun x => circleR X G B σ x ^ 2) shiftDomain →
    (∑ k ∈ S, minorEnergy X θ (circleR X G B σ) k) ≤ X^(θ-ρ+2*ε) := by
  filter_upwards [minor_divisor_middle ep θ,eventually_gt_atTop 0] with X d xp
  intro G B σ ρ S hs sq i
  let R := circleR X G B σ
  have b := (mul_le_mul_of_nonneg_left (minor_bessel (circleR_integrable ..) i S) xp.le).trans sq
  calc
    _ ≤ ∑ k ∈ S, X * (‖minorCoeff R k‖^2 * X^(θ+ε)) := by
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (d k (hs k hk).1 (hs k hk).2) (sq_nonneg _)) xp.le
    _ = (X * ∑ k ∈ S, ‖minorCoeff R k‖^2) * X^(θ+ε) := by rw [← mul_sum,← sum_mul,mul_assoc]
    _ ≤ X^(-ρ+ε) * X^(θ+ε) := mul_le_mul_of_nonneg_right b (by positivity)
    _ = _ := by rw [← rpow_add xp]; congr 1; ring

/-! ### MinorParseval -/

lemma minor_parseval (m : MemLp U 2 shiftMeasure) :
    HasSum (fun k => ‖minorCoeff U k‖^2) (∫ x in shiftDomain, U x^2) := by
  have a := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  have b : MemLp (fun x => (U x:ℂ)) 2 shiftMeasure := by
    apply (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable m.aestronglyMeasurable)).mpr
    simpa only [Function.comp_apply,Complex.norm_real] using a
  have h := hasSum_sq_fourierCoeffOn (show (0:ℝ)<1 by norm_num) b
  simp only [sub_zero,inv_one,one_smul,intervalIntegral.integral_of_le zero_le_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  refine h.congr_fun fun k => ?_
  rw [fourierCoeffOn_eq_integral,sub_zero,div_one,one_smul,
    intervalIntegral.integral_of_le zero_le_one,minorCoeff]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [fourier_coe_apply,smul_eq_mul,mul_comm (U x:ℂ)]
  unfold e
  push_cast
  apply congrArg (fun a : ℂ => Complex.exp a * (U x : ℂ))
  ring

lemma minor_coeff_shift (per : Function.Periodic U 1) (t : ℝ) (k : ℤ) :
    minorCoeff (fun x => U (x+t)) k = e (k*t) * minorCoeff U k := by
  let f := fun x => (U x:ℂ) * e (-((k:ℝ)*x))
  have p : Function.Periodic f 1 := by
    intro x
    simp only [f,per x,mul_add,mul_one,neg_add,← Int.cast_neg,e_add_int]
  have h : (∫ x in shiftDomain, f (x+t)) = ∫ x in shiftDomain, f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right,zero_add,add_comm 1 t,
      integral_add_one_eq_of_periodic _ p,intervalIntegral.integral_of_le zero_le_one]
  change _ = _ * (∫ x in shiftDomain, f x)
  rw [← h,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  unfold f
  rw [mul_left_comm,← e_add]
  rw [show (k:ℝ)*t + -((k:ℝ)*(x+t)) = -((k:ℝ)*x) by ring]

/-! ### MinorPolar -/

lemma real_L2_square (m : MemLp U 2 shiftMeasure) :
    IntegrableOn (fun x => U x^2) shiftDomain := by
  simpa only [Real.norm_eq_abs,sq_abs,IntegrableOn,shiftMeasure] using
    (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m

lemma minor_coeff_int (h : IntegrableOn U shiftDomain) (k : ℤ) :
    IntegrableOn (fun x => (U x:ℂ)*e (-(k*x))) shiftDomain := by
  have i : IntegrableOn (fun x => (U x:ℂ)) (Set.Icc (0:ℝ) 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr (Integrable.ofReal h)
  exact (i.mul_continuousOn (show ContinuousOn (fun x : ℝ => e (-(k*x))) (Set.Icc 0 1) by
    unfold e; fun_prop) isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

theorem minor_polar {V : ℝ → ℝ} (h : MemLp U 2 shiftMeasure) (m : MemLp V 2 shiftMeasure) :
    HasSum (fun k => (minorCoeff V k * conj (minorCoeff U k)).re)
      (∫ x in shiftDomain, U x * V x) := by
  have f := minor_parseval (m.add h)
  have g := ((f.sub (minor_parseval m)).sub (minor_parseval h)).div_const 2
  have j : IntegrableOn (fun x => U x * V x) shiftDomain := h.integrable_mul m
  have e : ((∫ x in shiftDomain, ((V+U) x)^2) -
      (∫ x in shiftDomain, V x^2) - (∫ x in shiftDomain, U x^2))/2 =
        ∫ x in shiftDomain, U x * V x := by
    have d : IntegrableOn (fun x => V x^2 + U x^2) shiftDomain :=
      (real_L2_square m).add (real_L2_square h)
    simp_rw [show ∀ x, (V+U) x ^ 2 = (V x^2+U x^2)+2*(U x*V x) by
      intro x; rw [Pi.add_apply]; ring]
    rw [integral_add d (j.const_mul 2),integral_const_mul,
      integral_add (real_L2_square m) (real_L2_square h)]
    ring
  rw [e] at g
  refine g.congr_fun fun k => ?_
  have a : minorCoeff (V+U) k = minorCoeff V k + minorCoeff U k := by
    simp only [minorCoeff,Pi.add_apply,Complex.ofReal_add,add_mul]
    exact integral_add (minor_coeff_int (m.integrable (by norm_num)) k)
      (minor_coeff_int (h.integrable (by norm_num)) k)
  rw [a,← Complex.normSq_eq_norm_sq,Complex.normSq_add,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  ring

/-! ### MinorCorrelation -/

lemma minor_shift_mem (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) (t : ℝ) :
    MemLp (fun x => U (x+t)) 2 shiftMeasure := by
  apply (memLp_two_iff_integrable_sq_norm
    (um.comp (show Measurable (fun x : ℝ => x+t) by fun_prop)).aestronglyMeasurable).mpr
  simp only [Function.comp_apply,Real.norm_eq_abs,sq_abs]
  exact shift_int (U:=fun x => U x^2) (fun x => by simp only [p x]) (real_L2_square h) t

def minorCorr (U : ℝ → ℝ) (t : ℝ) := ∫ x in shiftDomain, U x * U (x+t)

lemma minor_corr (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) (t : ℝ) :
    HasSum (fun k : ℤ => ‖minorCoeff U k‖^2 * (e (k*t)).re) (minorCorr U t) := by
  refine (minor_polar h (minor_shift_mem um p h t)).congr_fun fun k => ?_
  rw [minor_coeff_shift p,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma minor_modulus (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) {d : ℕ} (dp : 0 < d) (t : ℝ) :
    HasSum (fun k : ℤ => ‖minorCoeff U k‖^2 * (e (k*t)).re *
      (if d ∣ k.natAbs then (d:ℝ)/tau d else 0))
      ((tau d)⁻¹ * ∑ a ∈ range d, minorCorr U (a/(d:ℝ)+t)) := by
  have a := hasSum_sum (s:=range d) (fun a _ => minor_corr um p h (a/(d:ℝ)+t))
  refine (a.mul_left (tau d)⁻¹).congr_fun fun k => ?_
  rw [← mul_sum,← Complex.re_sum]
  have b : (∑ a ∈ range d, e ((k:ℝ)*(a/(d:ℝ)+t))) =
      (if d ∣ k.natAbs then (d:ℂ) else 0) * e (k*t) := by
    have eq := major_integer_orthogonality dp k
    simp only [Int.natCast_dvd] at eq
    rw [← eq,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [← e_add]
    congr 1
    ring
  rw [b]
  by_cases u : d ∣ k.natAbs <;> simp [u]; ring

/-! ### MinorComplete -/

def completeCorr (X θ t : ℝ) (U : ℝ → ℝ) :=
  X * ∑ d ∈ moduli X θ, (tau d)⁻¹ * ∑ a ∈ range d, minorCorr U (a/(d:ℝ)+t)

theorem minor_complete (xp : 0 < X) (θ T t : ℝ)
    (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) (nn : ∀ x, 0 ≤ U x) :
    minorForm X θ T t U U ≤ completeCorr X θ t U := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => ?_) xp.le
  rw [mul_sum]
  have k : 0 ≤ (tau d)⁻¹ := by unfold tau; positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun a => a.Coprime d) (range d))
    (fun a _ _ => mul_nonneg k (integral_nonneg (fun _ => mul_nonneg (nn _) (nn _)))))
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ k
  simp only [add_assoc]
  exact setIntegral_mono_set (h.integrable_mul (minor_shift_mem um p h _))
    (Eventually.of_forall fun _ => mul_nonneg (nn _) (nn _))
    (Filter.Eventually.of_forall (fun _ hx => hx.1))

theorem spectrum_identity (X θ t : ℝ) (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) :
    HasSum (fun k : ℤ => minorEnergy X θ U k * (e (k*t)).re) (completeCorr X θ t U) := by
  have a := hasSum_sum (s:=moduli X θ)
    (fun d hd => minor_modulus um p h (d:=d) (mem_Icc.mp hd).1 t)
  refine (a.mul_left X).congr_fun fun k => ?_
  rw [minorEnergy,minorDivisor,sum_filter,← mul_sum]
  ring

lemma minor_energy_nn (xp : 0 < X) (θ : ℝ) (U : ℝ → ℝ) (k : ℤ) :
    0 ≤ minorEnergy X θ U k :=
  mul_nonneg xp.le (mul_nonneg (sq_nonneg _) (minor_divisor_nn ..))

lemma minor_energy_cap (xp : 0 < X) (θ T t : ℝ) (um : Measurable U)
    (p : Function.Periodic U 1) (h : MemLp U 2 shiftMeasure) (nn : ∀ x, 0 ≤ U x)
    {D : ℝ} (b : ∀ S : Finset ℤ, ∑ k ∈ S, minorEnergy X θ U k ≤ D) :
    minorForm X θ T t U U ≤ D := by
  refine (minor_complete xp θ T t um p h nn).trans
    (le_of_tendsto (spectrum_identity X θ t um p h) ?_)
  refine Eventually.of_forall fun S => le_trans (sum_le_sum fun k _ => ?_) (b S)
  exact mul_le_of_le_one_right (minor_energy_nn xp θ U k)
    ((Complex.re_le_norm _).trans_eq (norm_e _))

/-! ### MinorFar -/

def FarDecay (X : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ k : ℤ, X^(40:ℕ) < (k.natAbs:ℝ) → ‖minorCoeff U k‖ ≤ X^(10:ℕ) / (k.natAbs:ℝ)

lemma minor_far_sum (xp : 2 ≤ X) (S : Finset ℤ)
    (hs : ∀ k ∈ S, X^(40:ℕ) < (k.natAbs:ℝ)) :
    (∑ k ∈ S, 1/(k.natAbs:ℝ)^2) ≤ 4/X^(40:ℕ) := by
  let J := ⌊X^(40:ℕ)⌋₊
  have x : 1 ≤ X := by linarith
  have l : 2 ≤ X^(40:ℕ) := xp.trans (le_self_pow₀ x (by decide))
  have jp : 1 ≤ J := (Nat.one_le_floor_iff _).mpr (by linarith)
  have b (k : ℤ) (hk : k ∈ S) : J < k.natAbs := by
    exact_mod_cast (Nat.floor_le (by positivity)).trans_lt (hs k hk)
  have m : (∑ k ∈ S, 1/(k.natAbs:ℝ)^2) ≤ 1/(J:ℝ) + 1/(J:ℝ) := by
    rw [← sum_filter_add_sum_filter_not S (fun k => 0 ≤ k)]
    refine add_le_add (arc_inv_one jp _ Int.natAbs ?_
      (fun k hk => b k (mem_filter.mp hk).1)) (arc_inv_one jp _ Int.natAbs ?_
      (fun k hk => b k (mem_filter.mp hk).1))
    all_goals
      intro i hi j hj e
      have a := (mem_filter.mp hi).2
      have c := (mem_filter.mp hj).2
      omega
  refine m.trans ?_
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have j : X^(40:ℕ) < J+1 := Nat.lt_floor_add_one _
  linarith

lemma minor_far (xp : 2 ≤ X) (th : θ ≤ 1/2) (h : FarDecay X U)
    (S : Finset ℤ) (hs : ∀ k ∈ S, X^(40:ℕ) < (k.natAbs:ℝ)) :
    (∑ k ∈ S, minorEnergy X θ U k) ≤ 4 * X^(-18:ℝ) := by
  have p : 0 < X := by linarith
  have d (k : ℤ) : minorDivisor X θ k ≤ X := by
    refine (minor_divisor_count p θ k).trans (le_trans ?_ (grid_scale (by linarith) th))
    rw [sq]
    refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le ..)).trans ?_)
      (by positivity)
    rw [moduli,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ k ∈ S, X^(22:ℕ) * (1/(k.natAbs:ℝ)^2) := by
      refine sum_le_sum fun k hk => ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (h k (hs k hk)) 2)
        (d k) (minor_divisor_nn ..) (by positivity)) p.le).trans_eq ?_
      ring
    _ ≤ X^(22:ℕ) * (4/X^(40:ℕ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (minor_far_sum xp S hs) (by positivity)
    _ = _ := by
      rw [rpow_neg p.le,show X^(18:ℝ) = X^(18:ℕ) by norm_cast]
      field_simp

/-! ### MinorCut -/

lemma spectrum_cut (xp : 2 ≤ X) (th : θ ≤ 1/2)
    (um : Measurable U) (p : Function.Periodic U 1)
    (h : MemLp U 2 shiftMeasure) (nn : ∀ x, 0 ≤ U x)
    {L M : ℝ} (dc : minorEnergy X θ U 0 ≤ L)
    (mid : ∀ S : Finset ℤ, (∀ k ∈ S, k ≠ 0 ∧ (k.natAbs:ℝ) ≤ X^(40:ℕ)) →
      ∑ k ∈ S, minorEnergy X θ U k ≤ M)
    (far : FarDecay X U) (T t : ℝ) :
    minorForm X θ T t U U ≤ L + M + 4 * X^(-18:ℝ) := by
  have x : 0 < X := by linarith
  refine minor_energy_cap x θ T t um p h nn fun S => ?_
  let A := S.filter (fun k => (k.natAbs:ℝ) ≤ X^(40:ℕ))
  rw [← sum_filter_add_sum_filter_not S (fun k => (k.natAbs:ℝ) ≤ X^(40:ℕ))]
  refine add_le_add ?_ (minor_far xp th far _ (fun k hk => lt_of_not_ge (mem_filter.mp hk).2))
  change ∑ k ∈ A, minorEnergy X θ U k ≤ _
  rw [← sum_filter_add_sum_filter_not A (fun k => k = 0)]
  refine add_le_add ?_ (mid _ (fun k hk =>
    ⟨(mem_filter.mp hk).2,(mem_filter.mp (mem_filter.mp hk).1).2⟩))
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show A.filter (· = 0) ⊆ {0} from fun k hk => mem_singleton.mpr (mem_filter.mp hk).2)
    (fun k _ _ => minor_energy_nn x θ U k)) ?_
  rwa [sum_singleton]

/-! ### MinorSaving -/

lemma log_against_power (G : ℝ) {r : ℝ} (h : r < 0) :
    ∀ᶠ X : ℝ in atTop, X^r ≤ log X^(-G) := by
  filter_upwards [eventually_gt_atTop 1,shift_log_absorb G (neg_pos.mpr h)] with X x m
  have a := zero_lt_one.trans x
  rw [rpow_neg a.le] at m
  rw [rpow_neg (log_pos x).le]
  have l := log_pos x
  exact (le_inv_comm₀ (by positivity) (by positivity)).mpr m

lemma minor_dc_log (th : θ < 1/2) (G : ℝ) :
    ∀ᶠ X : ℝ in atTop, 64*log (2*X)^4 * X^(2*θ-1) ≤ 64*log X^(-G) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    log_against_power (G+8) (by linarith : 2*θ-1 < 0)] with X x l b
  have lp := log_pos x
  have y : log (2*X) ≤ log X^2 := by
    rw [log_mul (by norm_num) (by linarith)]
    nlinarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have w : log (2*X)^4 ≤ log X^(8:ℝ) := by
    rw [show log X^(8:ℝ) = (log X^2)^4 by rw [← pow_mul]; norm_cast]
    exact pow_le_pow_left₀ (log_nonneg (by linarith)) y _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 64))
    b (by have := zero_lt_one.trans x; positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc,← rpow_add lp,show (8:ℝ) + -(G+8) = -G by ring]

end

section
variable {X G B σ ρ ε θ : ℝ} {U : ℝ → ℝ}

variable {P : ℝ}

/-! ### MinorTarget -/

/-- 远尾条件必须使用分解给出的同一组 B 和 σ。见第 25 章 circle_tail。 -/
def CircleTail (G B σ : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, FarDecay X (circleR X G B σ)

theorem minor_of_decay (th : θ < 1/2) (ep : 0 < ε) (gap : θ-ρ+2*ε < 0)
    (h : ∀ᶠ X : ℝ in atTop, MinorReduction X θ G B σ P ρ ε)
    (f : CircleTail G B σ) : MinorGoal θ G P := by
  refine ⟨8621,by norm_num,?_⟩
  filter_upwards [h,f,eventually_ge_atTop 2,minor_mid ep θ,minor_dc_log th G,
    log_against_power G gap,log_against_power G (by norm_num : (-18:ℝ)<0),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X m far xp mid dc b c lg
  have lm : MemLp (circleR X G B σ) 2 shiftMeasure := by
    apply (memLp_two_iff_integrable_sq_norm (circleR_measurable ..).aestronglyMeasurable).mpr
    simp only [Real.norm_eq_abs,sq_abs]
    exact m.integrable
  intro T t ht
  have k := spectrum_cut xp th.le (circleR_measurable ..) (circleR_periodic X G B σ)
    lm (circleR_nonneg X G B σ) ((minor_dc m.scale.le θ G B σ).trans dc)
    (fun S hs => mid G B σ ρ S hs m.square m.integrable) far (log X^P) t
  have j := m.compare t ht
  unfold RemainingForm at j
  linarith only [k,b,c,j,rpow_le_rpow_of_exponent_le lg (show -G-8 ≤ -G by linarith)]

end

end GoldbachReview
end
