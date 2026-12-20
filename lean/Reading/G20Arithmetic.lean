import G16Decomposition

/-! # 20　主弧算术系数

由卷积与欧拉乘积恢复奇异主项，控制截尾二阶平均。
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section
namespace GoldbachReview

open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology

section
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
variable {p m n q l N : ℕ}

/-! ### MainArcLocal -/

/-- The local factor product P_N(m), with the same normalization as (4). -/
def mainArcP (N m : ℕ) : ℂ :=
  (m:ℂ) * admissibleCount N m / (m.totient : ℂ)^2

lemma mainArcP_prod (N : ℕ) (hm : 0 < m) :
    mainArcP N m = ∏ p ∈ m.primeFactors, (localFactor N p : ℂ) := by
  have ht := congrArg (fun r : ℚ => (r:ℂ)) (Nat.totient_eq_mul_prod_factors m)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
    Rat.cast_one, Rat.cast_inv] at ht
  simp only [mainArcP, admissibleCount, localFactor, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, one_div, Complex.ofReal_inv, prod_div_distrib, prod_pow, ht, mul_pow]
  rw [← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne') : (m:ℂ)^2 ≠ 0)]

/-- Links the argument q*s to the base q even when q and s have common prime factors. -/
def mainArcShift (N q : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, if p ∣ q then (1:ℂ) else (localFactor N p:ℂ), by simp⟩

lemma mainArcShift_apply (N q : ℕ) (hn : 0 < n) :
    mainArcShift N q n =
    ∏ p ∈ n.primeFactors, if p ∣ q then (1:ℂ) else (localFactor N p:ℂ) :=
  ite_eq_right hn.ne'

lemma mainArcShift_mult (N q : ℕ) :
    (mainArcShift N q).IsMultiplicative := by
  refine ⟨by simp [mainArcShift_apply], ?_⟩
  intro a b hc
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [mainArcShift_apply _ _ (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)),
    mainArcShift_apply _ _ (Nat.pos_of_ne_zero ha), mainArcShift_apply _ _ (Nat.pos_of_ne_zero hb),
    hc.primeFactors_mul, prod_union hc.disjoint_primeFactors]

lemma mainArcShift_pp (N q : ℕ) (hp : p.Prime) (hn : 0 < n) :
    mainArcShift N q (p^n) = if p ∣ q then (1:ℂ) else (localFactor N p:ℂ) := by
  rw [mainArcShift_apply N q (pow_pos hp.pos n), Nat.primeFactors_pow p hn.ne',
    hp.primeFactors, prod_singleton]

lemma mainArcP_shift (N : ℕ) (hq : 0 < q) (hn : 0 < n) :
    mainArcP N (q*n) = mainArcP N q * mainArcShift N q n := by
  rw [mainArcP_prod N (Nat.mul_pos hq hn), mainArcP_prod N hq, mainArcShift_apply N q hn,
    Nat.primeFactors_mul hq.ne' hn.ne', ← prod_filter_of_ne (s:=n.primeFactors)
    (p:=fun p => ¬ p ∣ q) (by intro p _ h he; simp [he] at h)]
  have hd : Disjoint q.primeFactors (n.primeFactors.filter (fun p => ¬ p ∣ q)) :=
    disjoint_left.mpr fun _ he hf => (mem_filter.mp hf).2 (Nat.dvd_of_mem_primeFactors he)
  have hu : q.primeFactors ∪ n.primeFactors =
      q.primeFactors ∪ n.primeFactors.filter (fun p => ¬ p ∣ q) := by
    ext p
    simp only [mem_union,mem_filter,Nat.mem_primeFactors,hq.ne',ne_eq,not_false_eq_true]
    tauto
  rw [hu,prod_union hd]
  exact congrArg (_ * ·) (prod_congr rfl fun p hp => (ite_eq_right (mem_filter.mp hp).2).symm)

/-! ### MainArcRam -/

def mainArcDelta (N : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n ∣ N then (n:ℂ) else 0, by simp⟩

lemma mainArcDelta_apply (N n : ℕ) :
    mainArcDelta N n = if n ∣ N then (n:ℂ) else 0 := rfl

lemma mainArcDelta_mult (N : ℕ) : (mainArcDelta N).IsMultiplicative := by
  refine ⟨by simp [mainArcDelta_apply], ?_⟩
  intro a b hc
  have h : a*b ∣ N ↔ a ∣ N ∧ b ∣ N :=
    ⟨fun t => ⟨dvd_of_mul_right_dvd t,dvd_of_mul_left_dvd t⟩,
      fun t => hc.mul_dvd_of_dvd_of_dvd t.1 t.2⟩
  simp only [mainArcDelta_apply,h,Nat.cast_mul]
  by_cases ha : a ∣ N <;> by_cases hb : b ∣ N <;> simp [ha,hb]

def mainArcRam (N : ℕ) : ArithmeticFunction ℂ :=
  (μ : ArithmeticFunction ℂ) * mainArcDelta N

lemma mainArcRam_mult (N : ℕ) : (mainArcRam N).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (mainArcDelta_mult N)

lemma mainArcRam_divisors (N l : ℕ) :
    mainArcRam N l = ∑ h ∈ l.divisors, (μ h:ℂ) * mainArcDelta N (l/h) := by
  rw [mainArcRam, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun h s => ((μ : ArithmeticFunction ℂ) h) * mainArcDelta N s)]
  rfl

theorem mainArcRam_center (N : ℕ) (hl : 0 < l) :
    mainArcRam N l = majorCenter 1 l N := by
  rw [major_center_mobius Nat.one_pos hl,mainArcRam_divisors]
  simp only [majorOrthogonal,one_mul,Int.natCast_dvd_natCast,mainArcDelta_apply]

lemma mainArcRam_prime (N : ℕ) (hp : p.Prime) :
    mainArcRam N p = if p ∣ N then (p:ℂ)-1 else -1 := by
  rw [mainArcRam_divisors,hp.divisors,sum_pair hp.ne_one.symm,
    Nat.div_one,Nat.div_self hp.pos,moebius_apply_prime hp]
  simp [mainArcDelta_apply]
  split <;> ring

def mainArcCoeff (N q : ℕ) : ArithmeticFunction ℂ :=
  (μ : ArithmeticFunction ℂ) * mainArcShift N q

lemma mainArcCoeff_mult (N q : ℕ) : (mainArcCoeff N q).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (mainArcShift_mult N q)

lemma mainArcCoeff_sum (N q n : ℕ) :
    (∑ d ∈ n.divisors, mainArcCoeff N q d) = mainArcShift N q n := by
  rw [← coe_mul_zeta_apply, mainArcCoeff, mul_comm (μ : ArithmeticFunction ℂ),
    mul_assoc, coe_moebius_mul_coe_zeta, mul_one]

lemma mainArcCoeff_pp (N q : ℕ) (hp : p.Prime) (k : ℕ) :
    mainArcCoeff N q (p^(k+1)) =
      mainArcShift N q (p^(k+1)) - mainArcShift N q (p^k) := by
  rw [← mainArcCoeff_sum, ← mainArcCoeff_sum N q (p^k),
    Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp,
    sum_range_succ,add_sub_cancel_left]

lemma mainArcCoeff_prime (N q : ℕ) (hp : p.Prime) :
    mainArcCoeff N q p =
      if p ∣ q then 0 else (localFactor N p:ℂ) - 1 := by
  have h := mainArcCoeff_pp N q hp 0
  rw [mainArcShift_pp N q hp Nat.one_pos, pow_zero, (mainArcShift_mult N q).map_one,
    zero_add, pow_one] at h
  rw [h]
  split <;> simp

/-! ### MainArcConvolution -/

lemma mainArcRam_local (N : ℕ) (hp : p.Prime) :
    (localFactor N p:ℂ)-1 = mainArcRam N p / (p.totient:ℂ)^2 := by
  have h := congrArg (fun t : ℝ => (t:ℂ)) (factor_deviation N hp)
  rw [mainArcRam_prime N hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases hd : p ∣ N <;> simpa [hd] using h

/-- Evaluate the shifted Möbius convolution at all indices, including non-squarefree ones. -/
theorem mainArcCoeff_eq (N q l : ℕ) :
    mainArcCoeff N q l = if l.Coprime q then
      (μ l:ℂ)^2 * mainArcRam N l / (l.totient:ℂ)^2 else 0 := by
  induction l using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [(mainArcCoeff_mult N q).map_one, (mainArcRam_mult N).map_one]
  | prime_pow p k hp hk =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_cases hj : j = 0
    · subst j
      rw [pow_one, mainArcCoeff_prime N q hp, moebius_apply_prime hp,
        mainArcRam_local N hp]
      by_cases hd : p ∣ q <;> simp [hp.coprime_iff_not_dvd,hd]
    · rw [mainArcCoeff_pp N q hp j, mainArcShift_pp N q hp hk,
        mainArcShift_pp N q hp (Nat.pos_of_ne_zero hj), sub_self, moebius_apply_prime_pow hp hk.ne']
      simp [hj]
  | coprime a b _ _ hc ea eb =>
    rw [(mainArcCoeff_mult N q).map_mul_of_coprime hc,ea,eb,
      isMultiplicative_moebius.map_mul_of_coprime hc, (mainArcRam_mult N).map_mul_of_coprime hc,
      Nat.totient_mul hc, Nat.cast_mul, Int.cast_mul]
    simp only [Nat.coprime_mul_iff_left]
    split_ifs <;> first | solve | ring | tauto

lemma mainArcCoeff_divisors (N q l : ℕ) :
    mainArcCoeff N q l = ∑ h ∈ l.divisors, (μ h:ℂ) * mainArcShift N q (l/h) := by
  rw [mainArcCoeff, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun h s => ((μ : ArithmeticFunction ℂ) h) * mainArcShift N q s)]
  rfl

lemma mainArcCoeff_inversion (N q : ℕ) (T : ℝ) :
    (∑ s ∈ Icc 1 ⌊T⌋₊, majorMobius T s * mainArcShift N q s) =
    ∑ l ∈ Icc 1 ⌊T⌋₊, mainArcCoeff N q l := by
  simp only [mainArcCoeff_divisors,majorMobius,Nat.floor_div_natCast,sum_mul]
  exact (major_swap_divisors _ (fun h s => (μ h:ℂ) * mainArcShift N q s)).symm

def mainArcFinite (N q : ℕ) (T : ℝ) : ℂ :=
  (q:ℂ) / (q.totient:ℂ)^2 *
    ∑ l ∈ Icc 1 ⌊T⌋₊ with l.Coprime q, (μ l:ℂ)^2 * majorCenter 1 l N / (l.totient:ℂ)^2

lemma mainArcFinite_eq (N q : ℕ) (T : ℝ) :
    mainArcFinite N q T = (q:ℂ) / (q.totient:ℂ)^2 *
      ∑ l ∈ Icc 1 ⌊T⌋₊, mainArcCoeff N q l := by
  rw [mainArcFinite,sum_filter]
  exact congrArg (_ * ·) (sum_congr rfl fun l hl => by
    rw [mainArcCoeff_eq, mainArcRam_center N (mem_Icc.mp hl).1])

/-- Equation (4) of the revised manuscript. -/
theorem mainArc_four (hq : 0 < q) (ev : Even N) (T : ℝ) :
    (admissibleCount N q:ℂ)⁻¹ * (∑ s ∈ Icc 1 ⌊T⌋₊, majorMobius T s * mainArcP N (q*s)) =
    mainArcFinite N q T := by
  have hq' : (admissibleCount N q:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (admissibleCount_pos ev hq).ne'
  rw [mainArcFinite_eq, ← mainArcCoeff_inversion, mul_sum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [mainArcP_shift N hq (mem_Icc.mp hs).1, mainArcP]
  field_simp

end

section
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

/-! ### MainArcModel -/

def mainArcWave (X β : ℝ) : ℂ := ∫ y in (0:ℝ)..2*X, e (β*y)

def mainArcKernel (X t : ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  mainArcWave X (β+t) * mainArcWave X β * e (-(N:ℝ)*β)

def mainArcIntegral (X T t : ℝ) (N : ℕ) : ℂ :=
  ∫ β in -(T/X)..T/X, mainArcKernel X t N β

lemma mainArcWave_continuous (X : ℝ) : Continuous (mainArcWave X) := by
  have h : Continuous (fun p : ℝ × ℝ => e (p.1*p.2)) := by unfold e; fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun β t : ℝ => e (β*t)) h 0 (2*X)

lemma mainArcKernel_continuous (X t : ℝ) (N : ℕ) : Continuous (mainArcKernel X t N) :=
  (((mainArcWave_continuous X).comp (continuous_id'.add continuous_const)).mul
    (mainArcWave_continuous X)).mul (major_wave_cont (-(N:ℝ)))

def mainArcProduct (f : ℝ → ℝ → ℕ → ℕ → ℂ) (X t β : ℝ) (q s a N : ℕ) : ℂ :=
  if h : 0 < q*s then
    let _ : NeZero (q*s) := ⟨h.ne'⟩
    ∑ r ∈ majorLifts (Nat.dvd_mul_right q s) a,
      f (2*X) (β+t) (q*s) r.val * f (2*X) β (q*s) ((N:ZMod (q*s))-r).val
  else 0

lemma mainArcProduct_sub (X t β : ℝ) (q s a N : ℕ) :
    mainArcProduct majorColumn X t β q s a N - mainArcProduct majorModel X t β q s a N =
    majorPairAt X t β q s a N := by
  by_cases h : 0 < q*s <;> simp [mainArcProduct,majorPairAt,majorPair,h,sum_sub_distrib]

lemma mainArcModel_sum [NeZero q] [NeZero m] (d : q ∣ m)
    (ha : admissible N q a) (ev : Even N) (X β γ : ℝ) :
    (∑ r ∈ majorLifts d a, majorModel (2*X) β m r.val *
      majorModel (2*X) γ m ((N:ZMod m)-r).val) =
    ((admissibleCount N m:ℂ) / admissibleCount N q / (m.totient:ℂ)^2) *
      (mainArcWave X β * mainArcWave X γ) := by
  have h := congrArg (fun t : ℝ => (t:ℂ)) (major_both_count d ha ev)
  simp only [Complex.ofReal_natCast,Complex.ofReal_div] at h
  rw [← h]
  calc
    _ = ∑ _r ∈ majorBoth d a N, ((m.totient:ℂ)⁻¹ * mainArcWave X β) *
        ((m.totient:ℂ)⁻¹ * mainArcWave X γ) := by
      rw [majorBoth,sum_filter]
      refine sum_congr rfl fun r _ => ?_
      unfold majorModel majorDensity mainArcWave
      split_ifs <;> first | solve | simp | tauto
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

lemma mainArcProduct_model (hq : 0 < q) (hs : 0 < s) (ha : admissible N q a)
    (ev : Even N) (X t β : ℝ) :
    mainArcProduct majorModel X t β q s a N * e (-(N:ℝ)*β) =
    (admissibleCount N (q*s):ℂ) / admissibleCount N q / ((q*s).totient:ℂ)^2 *
      mainArcKernel X t N β := by
  have h := Nat.mul_pos hq hs
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero (q*s) := ⟨h.ne'⟩
  rw [mainArcProduct, dite_eq_left h]
  rw [mainArcModel_sum (Nat.dvd_mul_right q s) ha ev, mul_assoc, mainArcKernel]

def mainArcDiscrete (X T t : ℝ) (q a N : ℕ) : ℂ :=
  ∑ s ∈ Icc 1 ⌊T⌋₊, (q:ℂ)*s*majorMobius T s *
    ∫ β in -(T/X)..T/X, mainArcProduct majorColumn X t β q s a N * e (-(N:ℝ)*β)

theorem mainArcDiscrete_eq (hq : 0 < q) (ha : admissible N q a) (ev : Even N)
    (X T t : ℝ) :
    mainArcDiscrete X T t q a N =
      majorReplacement X T t q a N + mainArcFinite N q T * mainArcIntegral X T t N := by
  rw [mainArcDiscrete,majorReplacement, ← mainArc_four hq ev T,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  let D := (admissibleCount N (q*s):ℂ) / admissibleCount N q / ((q*s).totient:ℂ)^2
  have eq (β : ℝ) : mainArcProduct majorColumn X t β q s a N * e (-(N:ℝ)*β) =
      majorPairAt X t β q s a N * e (-(N:ℝ)*β) + D * mainArcKernel X t N β := by
    rw [sub_eq_iff_eq_add.mp (mainArcProduct_sub X t β q s a N)]
    rw [add_mul,mainArcProduct_model hq (mem_Icc.mp hs).1 ha ev]
  simp_rw [eq]
  rw [intervalIntegral.integral_add (g:=fun β => D * mainArcKernel X t N β) (major_pair_interval X T t q s a N)
      ((continuous_const.mul (mainArcKernel_continuous X t N)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,mul_add,majorContribution,mainArcP,Nat.cast_mul]
  unfold D mainArcIntegral
  ring

end

section
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
variable {p m n q l N : ℕ}

/-! ### MainArcEulerBound -/

/-- Positive multiplicative weights carried by squarefree integers. -/
def mainArcSq (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n then ∏ p ∈ n.primeFactors, w p else 0, by simp⟩

lemma mainArcSq_apply (w : ℕ → ℝ) (n : ℕ) :
    mainArcSq w n = if Squarefree n then ∏ p ∈ n.primeFactors, w p else 0 := rfl

lemma mainArcSq_mult (w : ℕ → ℝ) : (mainArcSq w).IsMultiplicative := by
  refine ⟨by simp [mainArcSq_apply], ?_⟩
  intro a b hc
  simp only [mainArcSq_apply,Nat.squarefree_mul hc,hc.primeFactors_mul,
    prod_union hc.disjoint_primeFactors]
  split_ifs <;> first | solve | simp | tauto

lemma mainArcSq_prime (w : ℕ → ℝ) (hp : p.Prime) : mainArcSq w p = w p := by
  simp [mainArcSq_apply, hp.primeFactors,hp.prime.squarefree]

lemma mainArcSq_nonneg {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (n : ℕ) :
    0 ≤ mainArcSq w n := by
  rw [mainArcSq_apply]
  split
  · exact prod_nonneg fun p _ => hw p
  · exact le_rfl

lemma mainArcSq_product (w : ℕ → ℝ) {u : Finset ℕ} (hu : ∀ p ∈ u, p.Prime) :
    (∑ d ∈ (∏ p ∈ u, p).divisors, mainArcSq w d) =
    ∏ p ∈ u, (1 + w p) := by
  have hs := Nat.squarefree_prod_primeFactors (∏ p ∈ u, p)
  rw [Nat.primeFactors_prod hu] at hs
  rw [← (mainArcSq_mult w).prodPrimeFactors_one_add_of_squarefree hs,Nat.primeFactors_prod hu]
  exact prod_congr rfl fun p hp => by rw [mainArcSq_prime w (hu p hp)]

lemma mainArcSq_bound {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (k : ℕ) :
    (∑ n ∈ range k, mainArcSq w n) ≤
      ∏ p ∈ (range k).filter Nat.Prime, (1+w p) := by
  let u := (range k).filter Nat.Prime
  have hu : ∀ p ∈ u, p.Prime := fun _ h => (mem_filter.mp h).2
  rw [← mainArcSq_product w hu, ← sum_filter_of_ne (p:=Squarefree)
    (by intro n _ h; by_contra hn; simp [mainArcSq_apply,hn] at h)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => mainArcSq_nonneg hw n)
  intro n hn
  obtain ⟨hk,hs⟩ := mem_filter.mp hn
  apply Nat.mem_divisors.mpr
  refine ⟨?_, (prod_pos fun p h => (hu p h).pos).ne'⟩
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
  apply prod_dvd_prod_of_subset
  intro p hp
  exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero)
    (Nat.dvd_of_mem_primeFactors hp)).trans_lt (mem_range.mp hk)), Nat.prime_of_mem_primeFactors hp⟩

def mainArcDecay (p : ℕ) : ℝ := 1 / (p:ℝ)^((3:ℝ)/2)

lemma mainArcDecay_pos (p : ℕ) : 0 ≤ mainArcDecay p := by unfold mainArcDecay; positivity

lemma mainArcDecay_sum : Summable mainArcDecay :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)

lemma mainArcDecay_eq (p : ℕ) : mainArcDecay p = √(p:ℝ)/(p:ℝ)^2 := by
  by_cases h : p = 0
  · simp [h,mainArcDecay,Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)]
  have hp : 0 < (p:ℝ) := by positivity
  rw [mainArcDecay,Real.sqrt_eq_rpow,div_eq_div_iff (by positivity) (by positivity),one_mul,
    ← Real.rpow_add hp,show (1:ℝ)/2+3/2 = 2 by norm_num, Real.rpow_two]

lemma mainArcDecay_ratio (p : ℕ) : (1 / √(p:ℝ))/(p:ℝ) = mainArcDecay p := by
  by_cases h : p = 0
  · simp [h,mainArcDecay_eq]
  have hp : 0 < (p:ℝ) := by positivity
  rw [mainArcDecay_eq, div_div,div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [congrArg (fun t => t*(p:ℝ)) (Real.sq_sqrt hp.le)]

def mainArcConstant (D : ℝ) := Real.exp (∑' p, D * mainArcDecay p)

lemma mainArcConstant_pos (D : ℝ) : 0 < mainArcConstant D := Real.exp_pos _

lemma mainArcDecay_product (u : Finset ℕ) {D : ℝ} (hd : 0 ≤ D) :
    (∏ p ∈ u, (1 + D * mainArcDecay p)) ≤ mainArcConstant D := by
  have hp (p : ℕ) := mul_nonneg hd (mainArcDecay_pos p)
  exact (Real.prod_one_add_le_exp_sum u hp).trans
    (Real.exp_le_exp.mpr ((mainArcDecay_sum.mul_left D).sum_le_tsum _ (fun p _ => hp p)))

/-! ### MainArcMajorant -/

def mainArcWeight (N p : ℕ) : ℝ :=
  if p ∣ N then 2 / √(p:ℝ) else 4 * mainArcDecay p

lemma mainArcWeight_nonneg (N p : ℕ) : 0 ≤ mainArcWeight N p := by
  unfold mainArcWeight
  split
  · positivity
  · exact mul_nonneg (by norm_num) (mainArcDecay_pos _)

lemma mainArcCoeff_prime_bound (N : ℕ) (hp : p.Prime) :
    √(p:ℝ) * ‖mainArcCoeff N 1 p‖ ≤ mainArcWeight N p := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hu : 0 < (p:ℝ) - 1 := by linarith
  have he : (localFactor N p:ℂ)-1 = ((localFactor N p-1:ℝ):ℂ) := by simp
  rw [mainArcCoeff_prime N 1 hp,ite_eq_right (Nat.Prime.not_dvd_one hp),he,
    Complex.norm_real,Real.norm_eq_abs,factor_deviation N hp, abs_div,abs_of_nonneg (sq_nonneg ((p:ℝ)-1)),
    mainArcWeight]
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd,ite_eq_left hd,abs_of_pos hu]
    field_simp
    nlinarith [Real.sq_sqrt hp0.le]
  · rw [ite_eq_right hd,ite_eq_right hd, abs_neg,abs_one,mainArcDecay_eq]
    rw [← mul_div_assoc,mul_one,← mul_div_assoc,mul_comm (4:ℝ)]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))

def mainArcRankin (N l : ℕ) : ℝ := √(l:ℝ) * ‖mainArcCoeff N 1 l‖

lemma mainArcRankin_nonneg (N l : ℕ) : 0 ≤ mainArcRankin N l := by
  unfold mainArcRankin; positivity

lemma mainArcRankin_bound (N l : ℕ) :
    mainArcRankin N l ≤ mainArcSq (mainArcWeight N) l := by
  unfold mainArcRankin
  induction l using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [(mainArcCoeff_mult N 1).map_one,(mainArcSq_mult (mainArcWeight N)).map_one]
  | prime_pow p k hp hk =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_cases hj : j = 0
    · subst j
      rw [pow_one,mainArcSq_prime _ hp]
      exact mainArcCoeff_prime_bound N hp
    · rw [mainArcCoeff_pp N 1 hp j,mainArcShift_pp N 1 hp hk,
        mainArcShift_pp N 1 hp (Nat.pos_of_ne_zero hj),sub_self,norm_zero,mul_zero]
      exact mainArcSq_nonneg (mainArcWeight_nonneg _) _
  | coprime a b _ _ hc ea eb =>
    rw [(mainArcCoeff_mult N 1).map_mul_of_coprime hc,(mainArcSq_mult _).map_mul_of_coprime hc,
      norm_mul,Nat.cast_mul,Real.sqrt_mul (by positivity),mul_mul_mul_comm]
    exact mul_le_mul ea eb (by positivity) (mainArcSq_nonneg (mainArcWeight_nonneg _) _)

def mainArcPrimeWeight (p : ℕ) := 2 / √(p:ℝ)

def mainArcEnvelope (N : ℕ) :=
  ∏ p ∈ N.primeFactors, (1 + mainArcPrimeWeight p)

lemma mainArcEnvelope_bound (hN : 0 < N) (u : Finset ℕ) (hu : ∀ p ∈ u, p.Prime) :
    (∏ p ∈ u, (1 + mainArcWeight N p)) ≤ mainArcConstant 4 * mainArcEnvelope N := by
  rw [← prod_filter_mul_prod_filter_not u (fun p => ¬ p ∣ N)]
  apply mul_le_mul _ _ (prod_nonneg (fun p _ => add_nonneg zero_le_one (mainArcWeight_nonneg N p)))
    (mainArcConstant_pos _).le
  · refine le_trans ?_ (mainArcDecay_product (u.filter (fun p => ¬p ∣ N)) (by norm_num))
    exact le_of_eq (prod_congr rfl fun p hp => by rw [mainArcWeight,ite_eq_right (mem_filter.mp hp).2])
  · let v := u.filter (fun p => ¬¬p ∣ N)
    have hv : v ⊆ N.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨hu p (mem_filter.mp hp).1,not_not.mp (mem_filter.mp hp).2,hN.ne'⟩
    unfold mainArcEnvelope
    rw [← prod_sdiff hv]
    have one : 1 ≤ ∏ p ∈ N.primeFactors \ v, (1 + mainArcPrimeWeight p) :=
      one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by unfold mainArcPrimeWeight; positivity)
    refine le_trans ?_ (le_mul_of_one_le_left (prod_nonneg (fun _ _ => by unfold mainArcPrimeWeight; positivity)) one)
    exact le_of_eq (prod_congr rfl fun p hp => by rw [mainArcWeight,
      ite_eq_left (Nat.dvd_of_mem_primeFactors (hv hp)),mainArcPrimeWeight])

/-! ### MainArcRankin -/

def mainArcH (N : ℕ) := ∑' l, mainArcRankin N l

lemma mainArcH_nonneg (N : ℕ) : 0 ≤ mainArcH N :=
  tsum_nonneg (mainArcRankin_nonneg N)

lemma mainArcH_partial (hN : 0 < N) (k : ℕ) :
    (∑ l ∈ range k, mainArcRankin N l) ≤ mainArcConstant 4 * mainArcEnvelope N :=
  (sum_le_sum (fun l _ => mainArcRankin_bound N l)).trans
    ((mainArcSq_bound (mainArcWeight_nonneg N) k).trans
      (mainArcEnvelope_bound hN _ (fun _ hp => (mem_filter.mp hp).2)))

theorem mainArcRankin_sum (hN : 0 < N) : Summable (mainArcRankin N) :=
  summable_of_sum_range_le (mainArcRankin_nonneg N) (mainArcH_partial hN)

theorem mainArcH_bound (hN : 0 < N) :
    mainArcH N ≤ mainArcConstant 4 * mainArcEnvelope N :=
  Real.tsum_le_of_sum_range_le (mainArcRankin_nonneg N) (mainArcH_partial hN)

lemma mainArcCoeff_norm (N q l : ℕ) :
    ‖mainArcCoeff N q l‖ ≤ ‖mainArcCoeff N 1 l‖ := by
  rw [mainArcCoeff_eq,mainArcCoeff_eq N 1,ite_eq_left (Nat.coprime_one_right _)]
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

lemma mainArcCoeff_abs (hN : 0 < N) (q : ℕ) :
    Summable (fun l => ‖mainArcCoeff N q l‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) (mainArcRankin_sum hN)
  by_cases h : l = 0
  · simp [h,mainArcRankin]
  exact (mainArcCoeff_norm N q l).trans (le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)))

lemma mainArcCoeff_tail (hN : 0 < N) (q : ℕ) {T : ℝ} (ht : 0 < T) :
    ‖(∑ l ∈ Icc 1 ⌊T⌋₊, mainArcCoeff N q l) - ∑' l, mainArcCoeff N q l‖ ≤
        mainArcH N / √T := by
  let s := Icc 1 ⌊T⌋₊
  let v := (↑s : Set ℕ)ᶜ
  have hs := mainArcCoeff_abs hN q
  rw [norm_sub_rev,← hs.of_norm.sum_add_tsum_compl (s:=s),add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm (hs.subtype (fun n => n ∈ v))).trans ?_
  rw [le_div_iff₀' (Real.sqrt_pos_of_pos ht),← tsum_mul_left]
  exact Summable.tsum_le_tsum_of_inj (fun i : v => (i:ℕ)) Subtype.val_injective
    (fun i _ => mainArcRankin_nonneg N i) (fun i => by
      by_cases hi : (i:ℕ) = 0
      · simp [hi,mainArcRankin]
      have hu : T < (i:ℕ) := by
        by_contra! h
        exact i.property (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hi,Nat.le_floor h⟩)
      exact mul_le_mul (Real.sqrt_le_sqrt hu.le) (mainArcCoeff_norm _ _ _) (norm_nonneg _)
        (Real.sqrt_nonneg _))
    ((hs.subtype (fun n => n ∈ v)).mul_left _) (mainArcRankin_sum hN)

/-! ### MainArcInfinite -/

lemma mainArcCoeff_series (N q : ℕ) (hp : p.Prime) :
    (∑' k : ℕ, mainArcCoeff N q (p^k)) =
    if p ∣ q then (1:ℂ) else (localFactor N p:ℂ) := by
  have hz (k : ℕ) (hk : k ∉ ({0,1} : Finset ℕ)) : mainArcCoeff N q (p^k) = 0 := by
    simp only [mem_insert,mem_singleton,not_or] at hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.1
    rw [mainArcCoeff_pp N q hp,mainArcShift_pp N q hp (by omega),
      mainArcShift_pp N q hp (by omega),sub_self]
  rw [tsum_eq_sum hz,sum_pair (by decide : (0:ℕ) ≠ 1),pow_zero,pow_one,
    (mainArcCoeff_mult N q).map_one,mainArcCoeff_prime N q hp]
  split <;> ring

lemma mainArcP_hasProd (N : ℕ) (hq : 0 < q) :
    HasProd (fun p : Nat.Primes => if p.val ∣ q then (localFactor N p.val:ℂ) else 1)
      (mainArcP N q) := by
  let f := fun n : ℕ => if n ∣ q then (localFactor N n:ℂ) else 1
  rw [mainArcP_prod N hq]
  have he : (∏ p ∈ q.primeFactors, (localFactor N p:ℂ)) =
      ∏ p ∈ q.primeFactors.subtype Nat.Prime, f p.val := by
    rw [prod_subtype_of_mem f (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    exact prod_congr rfl fun _ hp => (ite_eq_left (Nat.dvd_of_mem_primeFactors hp)).symm
  rw [he]
  exact hasProd_prod_of_ne_finset_one fun p h => ite_eq_right (fun hd =>
    h (mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.property,hd,hq.ne'⟩)))

theorem mainArcCoeff_infinite (hN : 0 < N) (hq : 0 < q) :
    mainArcP N q * (∑' n, mainArcCoeff N q n) = (singular N:ℂ) := by
  have h := (mainArcP_hasProd N hq).mul
    ((mainArcCoeff_mult N q).eulerProduct_hasProd (mainArcCoeff_abs hN q))
  have e : (fun p : Nat.Primes =>
      (if p.val ∣ q then (localFactor N p.val:ℂ) else 1) *
        ∑' k : ℕ, mainArcCoeff N q (p.val^k)) =
      fun p : Nat.Primes => (localFactor N p.val:ℂ) := by
    funext p
    rw [mainArcCoeff_series N q p.property]
    split <;> simp
  rw [e] at h
  exact h.unique ((singular_product hN).map Complex.ofRealHom Complex.continuous_ofReal)

theorem mainArcCoeff_recover (hN : 0 < N) (hq : 0 < q) (ev : Even N) :
    (q:ℂ)/(q.totient:ℂ)^2 * (∑' l, mainArcCoeff N q l) =
    ((singular N / admissibleCount N q:ℝ):ℂ) := by
  rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr
    (admissibleCount_pos ev hq).ne'),← mainArcCoeff_infinite hN hq,mainArcP]
  ring

theorem mainArcFinite_tail (hN : 0 < N) (hq : 0 < q) (ev : Even N) {T : ℝ} (ht : 0 < T) :
    ‖mainArcFinite N q T - ((singular N / admissibleCount N q:ℝ):ℂ)‖ ≤
      (q:ℝ)/(q.totient:ℝ)^2 * (mainArcH N / √T) := by
  rw [mainArcFinite_eq,← mainArcCoeff_recover hN hq ev,← mul_sub,norm_mul,norm_div,norm_pow,
    Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (mainArcCoeff_tail hN q ht) (by positivity)

/-! ### MainArcMoment -/

open LixiangAnalyticNumberTheory.AnalyticTools.Summation

def mainArcSquareWeight (d : ℕ) := 8 / √(d:ℝ)

lemma mainArcSquareWeight_nonneg (d : ℕ) : 0 ≤ mainArcSquareWeight d := by
  unfold mainArcSquareWeight; positivity

lemma mainArcPrimeWeight_bound (hp : p.Prime) :
    (1 + mainArcPrimeWeight p)^2 ≤ 1 + mainArcSquareWeight p := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu : 1 ≤ √(p:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
  unfold mainArcPrimeWeight mainArcSquareWeight
  field_simp
  nlinarith

lemma mainArcEnvelope_sq (hN : 0 < N) :
    mainArcEnvelope N ^ 2 ≤ ∑ d ∈ N.divisors, mainArcSq mainArcSquareWeight d := by
  have hp : ∀ p ∈ N.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  rw [mainArcEnvelope,← prod_pow]
  refine (prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ h => mainArcPrimeWeight_bound (hp _ h))).trans ?_
  rw [← mainArcSq_product _ hp]
  refine sum_le_sum_of_subset_of_nonneg ?_
    (fun n _ _ => mainArcSq_nonneg mainArcSquareWeight_nonneg n)
  intro n hn
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hn).trans (Nat.prod_primeFactors_dvd N),
    hN.ne'⟩

lemma mainArcSquareWeight_div (d : ℕ) :
    mainArcSq mainArcSquareWeight d / d =
    mainArcSq (fun p => 8 * mainArcDecay p) d := by
  rw [mainArcSq_apply,mainArcSq_apply]
  split
  · rename_i hs
    conv_lhs => arg 2; rw [← Nat.prod_primeFactors_of_squarefree hs,Nat.cast_prod]
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [← mainArcDecay_ratio,mainArcSquareWeight]
    ring
  · rw [zero_div]

lemma mainArcSquareWeight_harmonic (k : ℕ) :
    (∑ d ∈ Icc 1 k, mainArcSq mainArcSquareWeight d / d) ≤ mainArcConstant 8 := by
  have hp (p : ℕ) := mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mainArcDecay_pos p)
  simp only [mainArcSquareWeight_div]
  refine le_trans ?_ ((mainArcSq_bound hp (k+1)).trans (mainArcDecay_product _ (by norm_num)))
  exact sum_le_sum_of_subset_of_nonneg (fun d hd =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hd).2)) (fun d _ _ => mainArcSq_nonneg hp d)

lemma mainArcEnvelope_moment (k : ℕ) :
    (∑ n ∈ Icc 1 k, mainArcEnvelope n ^ 2) ≤ k * mainArcConstant 8 := by
  refine (sum_le_sum (fun n hn => mainArcEnvelope_sq (mem_Icc.mp hn).1)).trans ?_
  have he (n : ℕ) (hn : n ∈ Icc 1 k) :
      n.divisors.filter (fun d => d ≤ k) = n.divisors :=
    filter_true_of_mem (fun _ hd =>
      (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hn).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mainArcSquareWeight_harmonic k) (Nat.cast_nonneg _))
  calc
    _ = ∑ d ∈ Icc 1 k, ∑ _m ∈ Icc 1 (k/d), mainArcSq mainArcSquareWeight d := by
      rw [← sum_Icc_divisors_mul k k (fun d _ => mainArcSq mainArcSquareWeight d)]
      exact sum_congr rfl fun n hn => by rw [he n hn]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← mul_div_assoc]
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      rw [le_div_iff₀ (by positivity : 0 < (d:ℝ)),mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.div_mul_le_self k d)
        (mainArcSq_nonneg mainArcSquareWeight_nonneg _)

/-- The second moment is uniform in the natural upper endpoint. -/
theorem mainArcH_second_moment (k : ℕ) :
    (∑ n ∈ Icc 1 k, mainArcH n ^ 2) ≤ mainArcConstant 4 ^ 2 * (k * mainArcConstant 8) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mainArcEnvelope_moment k) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mainArcH_nonneg n) (mainArcH_bound (mem_Icc.mp hn).1) _

end

section
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

/-! ### MainArcFibre -/

lemma mainArcLift_pair [NeZero m] (d : q ∣ m) (a N : ℕ) (u : Finset ℕ) (F G : ℕ → ℂ) :
    (∑ r ∈ majorLifts d a,
      (∑ i ∈ u with i ≡ r.val [MOD m], F i) *
      (∑ j ∈ u with j ≡ ((N:ZMod m)-r).val [MOD m], G j)) =
    ∑ i ∈ u with i ≡ a [MOD q], ∑ j ∈ u with ((m:ℤ) ∣ (i:ℤ)+(j:ℕ)-N), F i * G j := by
  have h (i : ℕ) (r : ZMod m) : i ≡ r.val [MOD m] ↔ (i:ZMod m) = r := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  have g (i j : ℕ) :
      (j:ZMod m) = (N:ZMod m) - i ↔ ((m:ℤ) ∣ (i:ℤ)+(j:ℕ)-N) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_add,Int.cast_natCast,
      Int.cast_natCast,Int.cast_natCast]
    constructor <;> intro t <;> linear_combination t
  simp only [sum_filter,h,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]
  simp only [major_lift_test,map_natCast,ZMod.natCast_eq_natCast_iff,g,mul_sum,mul_ite,mul_zero]

def mainArcSeq (β : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n:ℂ) * e (β*n)

lemma mainArcProduct_discrete (hq : 0 < q) (hs : 0 < s) (a N : ℕ) (X t β : ℝ) :
    mainArcProduct majorColumn X t β q s a N =
      ∑ i ∈ Icc 1 ⌊2*X⌋₊ with i ≡ a [MOD q],
        ∑ j ∈ Icc 1 ⌊2*X⌋₊ with ((q*s:ℕ):ℤ) ∣ (i:ℤ)+(j:ℕ)-N,
          mainArcSeq (β+t) i * mainArcSeq β j := by
  have h := Nat.mul_pos hq hs
  let _ : NeZero (q*s) := ⟨h.ne'⟩
  rw [mainArcProduct,dite_eq_left h]
  exact mainArcLift_pair (Nat.dvd_mul_right q s) a N _ (mainArcSeq (β+t)) (mainArcSeq β)

def mainArcDensity (X t : ℝ) (q a N : ℕ) (x : ℝ) : ℂ :=
  majorColumn (2*X) (x+t) q a * (∑ j ∈ Icc 1 ⌊2*X⌋₊, mainArcSeq x j) * e (-(N:ℝ)*x)

lemma mainArcSeq_phase (i j a N m : ℕ) (t β : ℝ) :
    mainArcSeq (β + a/(m:ℝ) + t) i * mainArcSeq (β + a/(m:ℝ)) j *
      e (-(N:ℝ)*(β + a/(m:ℝ))) =
      e ((a:ℝ)*((i:ℤ)+(j:ℕ)-N:ℤ)/m) *
      (mainArcSeq (β+t) i * mainArcSeq β j * e (-(N:ℝ)*β)) := by
  unfold mainArcSeq
  have he : (β + a/(m:ℝ) + t) * i + (β + a/(m:ℝ)) * j + -(N:ℝ) * (β + a/(m:ℝ)) =
      (a:ℝ)*((i:ℤ)+(j:ℕ)-N:ℤ)/m + ((β+t)*i + β*j + -(N:ℝ)*β) := by push_cast; ring
  have hh := congrArg e he
  simp only [e_add] at hh
  linear_combination (ArithmeticFunction.vonMangoldt i:ℂ) *
    (ArithmeticFunction.vonMangoldt j:ℂ) * hh

lemma mainArcComm (u v w : Finset ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ l ∈ u, ∑ i ∈ v, ∑ j ∈ w, F l i j) =
      ∑ i ∈ v, ∑ j ∈ w, ∑ l ∈ u, F l i j := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma mainArcDensity_expand (X t β : ℝ) (q a N l : ℕ) :
    (∑ b ∈ range (q*l) with b.Coprime l,
      mainArcDensity X t q a N (β + b/(q*l:ℕ))) =
    ∑ i ∈ Icc 1 ⌊2*X⌋₊ with i ≡ a [MOD q], ∑ j ∈ Icc 1 ⌊2*X⌋₊,
      majorCenter q l ((i:ℤ)+j-N) * (mainArcSeq (β+t) i * mainArcSeq β j * e (-(N:ℝ)*β)) := by
  have he (x : ℝ) : majorColumn (2*X) (x+t) q a =
      ∑ i ∈ Icc 1 ⌊2*X⌋₊ with i ≡ a [MOD q], mainArcSeq (x+t) i := rfl
  simp only [mainArcDensity,he,sum_mul,mul_sum,mainArcSeq_phase,majorCenter]
  rw [mainArcComm,sum_comm]

theorem mainArcCenters_point (hq : 0 < q) (X T t β : ℝ) (a N : ℕ) :
    (∑ l ∈ Icc 1 ⌊T⌋₊, ∑ b ∈ range (q*l) with b.Coprime l,
      mainArcDensity X t q a N (β + b/(q*l:ℕ))) =
    ∑ s ∈ Icc 1 ⌊T⌋₊, (q:ℂ)*s*majorMobius T s *
      (mainArcProduct majorColumn X t β q s a N * e (-(N:ℝ)*β)) := by
  simp only [mainArcDensity_expand]
  rw [mainArcComm]
  simp only [← sum_mul,major_inversion hq T]
  calc
    _ = ∑ i ∈ Icc 1 ⌊2*X⌋₊ with i ≡ a [MOD q], ∑ j ∈ Icc 1 ⌊2*X⌋₊,
          ∑ s ∈ Icc 1 ⌊T⌋₊, (q:ℂ)*s*majorMobius T s *
            ((if ((q*s:ℕ):ℤ) ∣ (i:ℤ)+j-N then mainArcSeq (β+t) i * mainArcSeq β j else 0)
              * e (-(N:ℝ)*β)) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [sum_filter,sum_mul]
        exact sum_congr rfl fun s _ => by split <;> simp
    _ = _ := by
      rw [← mainArcComm]
      refine sum_congr rfl fun s hs => ?_
      rw [mainArcProduct_discrete hq (mem_Icc.mp hs).1]
      simp only [sum_filter,sum_mul,mul_sum,mul_ite,ite_mul,zero_mul,mul_zero]

end

end GoldbachReview
end
