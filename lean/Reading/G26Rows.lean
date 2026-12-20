import G21MajorArcs

/-! # 26　小弧加权求和

先对复系数做 Bessel 估计，再约分、扩大非负积分并合并权重。
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section
namespace GoldbachReview

open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
open MeasureTheory

section
variable {q d a h j N Q : ℕ} {X T t θ b A G P : ℝ}

/-! ### RowFractions -/

/-- Include zero as the unique reduced fraction with denominator one. -/
def rowNumerators (d : ℕ) := (range d).filter fun a => a.Coprime d

lemma row_fraction_gcd (hd : d ∣ q) (ha : a.Coprime d) :
    (a*(q/d)).gcd q = q/d := by
  conv_lhs => arg 2; rw [← Nat.mul_div_cancel' hd]
  rw [Nat.gcd_mul_right,ha.gcd_eq_one,one_mul]

lemma row_fraction_eq (hq : 0 < q) (hd : d ∣ q) (a : ℕ) :
    ((a*(q/d):ℕ):ℝ)/q = (a:ℝ)/d := by
  have hp := Nat.pos_of_dvd_of_pos hd hq
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast (show a*(q/d)*d = a*q by rw [mul_assoc,Nat.div_mul_cancel hd])

theorem row_fraction_sum (hq : 0 < q) (F : ℕ → ℝ) :
    (∑ j ∈ range q, F j) =
    ∑ d ∈ q.divisors, ∑ a ∈ rowNumerators d, F (a*(q/d)) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun i _ => i.2 * (q / i.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,a⟩ hi
    obtain ⟨hd,ha⟩ := mem_sigma.mp hi
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hp := Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_dvd_of_pos hdq hq)
    exact mem_range.mpr ((Nat.mul_lt_mul_of_pos_right
      (mem_range.mp (mem_filter.mp ha).1) hp).trans_eq (Nat.mul_div_cancel' hdq))
  · rintro ⟨d,a⟩ hi ⟨e,c⟩ hj he
    obtain ⟨hd,ha⟩ := mem_sigma.mp hi
    obtain ⟨hg,hc⟩ := mem_sigma.mp hj
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have heq : e ∣ q := Nat.dvd_of_mem_divisors hg
    change a*(q/d) = c*(q/e) at he
    have hdiv : q/d = q/e := by
      rw [← row_fraction_gcd hdq (mem_filter.mp ha).2,he,row_fraction_gcd heq (mem_filter.mp hc).2]
    have eq := congrArg (q / ·) hdiv
    rw [Nat.div_div_self hdq hq.ne',Nat.div_div_self heq hq.ne'] at eq
    subst e
    have hp := Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_dvd_of_pos hdq hq)
    rw [Nat.eq_of_mul_eq_mul_right hp he]
  · intro j hj
    let g := j.gcd q
    have gp : 0 < g := Nat.gcd_pos_of_pos_right j hq
    have gd : g ∣ q := Nat.gcd_dvd_right j q
    refine ⟨⟨q/g,j/g⟩,mem_sigma.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd gd,hq.ne'⟩,mem_filter.mpr ⟨mem_range.mpr ?_,
        Nat.coprime_div_gcd_div_gcd gp⟩⟩,?_⟩
    · rw [Nat.div_lt_iff_lt_mul gp,Nat.div_mul_cancel gd]
      exact mem_range.mp hj
    · change j/g * (q/(q/g)) = j
      rw [Nat.div_div_self gd hq.ne',Nat.div_mul_cancel (Nat.gcd_dvd_left j q)]

/-! ### RowMultiplicity -/

def rowModWeight (b : ℝ) (q : ℕ) := tau q ^ b / q

def rowMultiplicity (Q : ℕ) (b : ℝ) (d : ℕ) :=
  ∑ q ∈ Icc 1 Q with d ∣ q, rowModWeight b q

lemma rowModWeight_nonneg (b : ℝ) (q : ℕ) : 0 ≤ rowModWeight b q := by
  unfold rowModWeight tau
  positivity

lemma rowMultiplicity_nonneg (Q : ℕ) (b : ℝ) (d : ℕ) :
    0 ≤ rowMultiplicity Q b d :=
  sum_nonneg fun _ _ => rowModWeight_nonneg _ _

lemma row_divisors (hq : q ∈ Icc 1 Q) :
    q.divisors = (Icc 1 Q).filter fun d => d ∣ q := by
  ext d
  obtain ⟨hp,hu⟩ := mem_Icc.mp hq
  rw [Nat.mem_divisors,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans hu⟩,h.1⟩,
    fun h => ⟨h.2,(show 0 < q from hp).ne'⟩⟩

theorem row_weight_reorder (Q : ℕ) (b : ℝ) (F : ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q, rowModWeight b q * ∑ d ∈ q.divisors, F d) =
    ∑ d ∈ Icc 1 Q, rowMultiplicity Q b d * F d := by
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q with d ∣ q, rowModWeight b q * F d := by
      exact sum_congr rfl fun q hq => by rw [row_divisors hq,mul_sum]
    _ = _ := by
      simp only [rowMultiplicity,sum_mul,sum_filter,ite_mul,zero_mul]
      rw [sum_comm]

lemma row_multiples (hp : 0 < d) (Q : ℕ) (F : ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q with d ∣ q, F q) = ∑ h ∈ Icc 1 (Q/d), F (d*h) := by
  symm
  refine sum_bij (fun h _ => d*h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro h hh
    obtain ⟨l,u⟩ := mem_Icc.mp hh
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp l,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp u⟩,Nat.dvd_mul_right _ _⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e
  · intro q hq
    obtain ⟨t,hd⟩ := mem_filter.mp hq
    obtain ⟨l,u⟩ := mem_Icc.mp t
    exact ⟨q/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l hd) hp,
      Nat.div_le_div_right u⟩, Nat.mul_div_cancel' hd⟩

lemma rowModWeight_product (hd : 0 < d) (hh : 0 < h) (b : ℝ) :
    rowModWeight b (d*h) ≤ (tau d^⌈b⌉₊ / d) * (tau h^⌈b⌉₊ / h) := by
  have u : tau (d*h) ≤ tau d * tau h := by
    unfold tau
    exact_mod_cast LixiangAnalyticNumberTheory.DivisorProblems.card_divisors_mul_le d h
  have t := tau_ge_one_major (Nat.mul_pos hd hh)
  rw [rowModWeight,div_mul_div_comm,Nat.cast_mul,← mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have v : tau (d*h)^b ≤ tau (d*h)^⌈b⌉₊ := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le t (Nat.le_ceil b)
  exact v.trans (pow_le_pow_left₀ (zero_le_one.trans t) u _)

theorem rowMultiplicity_bound (x1 : 1 ≤ X) (qx : (Q:ℝ) ≤ X)
    (hd : 0 < d) (b : ℝ) :
    rowMultiplicity Q b d ≤ (tau d^⌈b⌉₊ / d) * (1+log X)^(2^⌈b⌉₊:ℕ) := by
  rw [rowMultiplicity,row_multiples hd]
  refine (sum_le_sum fun h hh => rowModWeight_product hd (mem_Icc.mp hh).1 b).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (major_harmonic x1 _
    ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans qx) _) (by unfold tau; positivity)

/-! ### RowWeightMoment -/

/-- Logarithmic loss D from the arithmetic weights before taking square roots. -/
def rowLossExponent (b : ℝ) : ℕ :=
  2^(⌈b⌉₊+1) + 2^(2*⌈b⌉₊+1)

def rowWeightMoment (Q : ℕ) (b : ℝ) :=
  ∑ d ∈ Icc 1 Q, ∑ _a ∈ rowNumerators d, tau d * rowMultiplicity Q b d ^ 2

lemma rowWeightMoment_nonneg (Q : ℕ) (b : ℝ) : 0 ≤ rowWeightMoment Q b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold tau; positivity

lemma row_weight_identity (hd : 0 < d) (m : ℕ) (z : ℝ) :
    d * (tau d * ((tau d^m / d) * z^(2^m:ℕ))^2) =
      z^(2^(m+1):ℕ) * (tau d^(2*m+1) / d) := by
  have dp : 0 < (d:ℝ) := by positivity
  rw [pow_succ 2 m,pow_mul,pow_add (tau d),mul_comm 2 m,pow_mul]
  field_simp

lemma rowWeightMoment_term (x1 : 1 ≤ X) (qx : (Q:ℝ) ≤ X)
    (hd : 0 < d) (b : ℝ) :
    (∑ _a ∈ rowNumerators d, tau d * rowMultiplicity Q b d ^ 2) ≤
      (1+log X)^(2^(⌈b⌉₊+1):ℕ) * (tau d^(2*⌈b⌉₊+1) / d) := by
  have hc : (rowNumerators d).card ≤ d := (card_filter_le ..).trans_eq (card_range _)
  rw [sum_const,nsmul_eq_mul,← row_weight_identity hd]
  exact mul_le_mul (Nat.cast_le.mpr hc)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rowMultiplicity_nonneg Q b d)
      (rowMultiplicity_bound x1 qx hd b) 2) (by unfold tau; positivity))
    (by unfold tau; positivity) (by positivity)

theorem rowWeightMoment_bound (x1 : 1 ≤ X) (qx : (Q:ℝ) ≤ X) (b : ℝ) :
    rowWeightMoment Q b ≤ (1+log X)^(rowLossExponent b) := by
  have lg := log_nonneg x1
  refine (sum_le_sum (s:=Icc 1 Q) fun d hd =>
    rowWeightMoment_term x1 qx (mem_Icc.mp hd).1 b).trans ?_
  rw [← mul_sum,rowLossExponent,pow_add (1+log X)]
  exact mul_le_mul_of_nonneg_left (major_harmonic x1 Q qx _) (by positivity)

theorem rowWeightMoment_log (x1 : 1 ≤ X) (lg : 1 ≤ log X) (qx : (Q:ℝ) ≤ X) (b : ℝ) :
    rowWeightMoment Q b ≤ 2^(rowLossExponent b) * log X^(rowLossExponent b) := by
  rw [← mul_pow]
  exact (rowWeightMoment_bound x1 qx b).trans
    (pow_le_pow_left₀ (by linarith) (by linarith) _)

/-! ### RowPower -/

/-- Positive integral on the actual minor set. In particular enlarging the set
    will only be used after Bessel has eliminated the complex phase. -/
def rowPower (X T t : ℝ) (q j : ℕ) :=
  ∫ x in Set.Ioc (0:ℝ) 1 ∩ minorSet X T q,
    primeSquare X x * primeSquare X (x + (j:ℝ)/q + t)

lemma rowPower_nonneg (X T t : ℝ) (q j : ℕ) :
    0 ≤ rowPower X T t q j :=
  integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma rowPower_reduction (hq : 0 < q) (hd : d ∣ q) (X T t : ℝ) (a : ℕ) :
    rowPower X T t q (a*(q/d)) ≤ rowPower X T t d a := by
  unfold rowPower
  simp_rw [row_fraction_eq hq hd a]
  exact setIntegral_mono_set (minor_integrable X T t d a)
    (ae_of_all _ (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (ae_of_all _ (fun _ h => ⟨h.1,minor_mono hq hd h.2⟩))

lemma rowPower_bessel (hq : 0 < q) (X T t : ℝ) (w : ℕ → ℝ) (S : Finset ℕ) :
    (∑ j ∈ range q, ∑ n ∈ S, w n * ‖mainArcMinorCoeff X T t q j n‖) ≤
      √(∑ n ∈ S, w n ^ 2) *
        ∑ d ∈ q.divisors, ∑ a ∈ rowNumerators d, √(rowPower X T t d a) := by
  rw [row_fraction_sum hq,mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt S w
    (fun n => ‖mainArcMinorCoeff X T t q (a*(q/d)) n‖)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    ((mainArcMinor_bessel X T t q (a*(q/d)) S).trans
      (rowPower_reduction hq (Nat.dvd_of_mem_divisors hd) X T t a))) (Real.sqrt_nonneg _)

def rowGrouped (X T t : ℝ) (Q : ℕ) (b : ℝ) :=
  ∑ d ∈ Icc 1 Q, ∑ a ∈ rowNumerators d,
    rowMultiplicity Q b d * √(rowPower X T t d a)

lemma rowGrouped_bessel (X T t : ℝ) (Q : ℕ) (b : ℝ) (w : ℕ → ℝ) (S : Finset ℕ) :
    (∑ q ∈ Icc 1 Q, rowModWeight b q *
      ∑ j ∈ range q, ∑ n ∈ S, w n * ‖mainArcMinorCoeff X T t q j n‖) ≤
      √(∑ n ∈ S, w n^2) * rowGrouped X T t Q b := by
  let F := fun d => ∑ a ∈ rowNumerators d, √(rowPower X T t d a)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, √(∑ n ∈ S, w n^2) *
        (rowModWeight b q * ∑ d ∈ q.divisors, F d) := by
      refine sum_le_sum fun q hq => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (rowPower_bessel (mem_Icc.mp hq).1 X T t w S)
        (rowModWeight_nonneg _ _)
    _ = _ := by
      rw [← mul_sum,row_weight_reorder]
      unfold rowGrouped
      simp only [F,mul_sum]

/-! ### RowGrouped -/

def rowReducedEnergy (X T t : ℝ) (Q : ℕ) :=
  ∑ d ∈ Icc 1 Q, ∑ a ∈ rowNumerators d, (tau d)⁻¹ * rowPower X T t d a

lemma rowReducedEnergy_form (X θ T t : ℝ) :
    X * rowReducedEnergy X T t ⌊X^θ⌋₊ =
      minorForm X θ T t (primeSquare X) (primeSquare X) := rfl

theorem rowGrouped_square (X T t : ℝ) (Q : ℕ) (b : ℝ) :
    rowGrouped X T t Q b ^ 2 ≤ rowWeightMoment Q b * rowReducedEnergy X T t Q := by
  let f := fun d => rowMultiplicity Q b d * √(tau d)
  let g := fun d a => √((tau d)⁻¹ * rowPower X T t d a)
  have eq₁ (d a : ℕ) (hd : d ∈ Icc 1 Q) :
      f d * g d a = rowMultiplicity Q b d * √(rowPower X T t d a) := by
    have hd' : 0 < tau d := zero_lt_one.trans_le (tau_ge_one_major (mem_Icc.mp hd).1)
    unfold f g
    rw [mul_assoc,← Real.sqrt_mul hd'.le,← mul_assoc,mul_inv_cancel₀ hd'.ne',one_mul]
  have eq₂ (d : ℕ) : f d^2 = tau d * rowMultiplicity Q b d ^ 2 := by
    unfold f
    rw [mul_pow,Real.sq_sqrt (by unfold tau; positivity),mul_comm]
  have eq₃ (d a : ℕ) : g d a ^ 2 = (tau d)⁻¹ * rowPower X T t d a :=
    Real.sq_sqrt (mul_nonneg (by unfold tau; positivity) (rowPower_nonneg _ _ _ _ _))
  have e : rowGrouped X T t Q b =
      ∑ d ∈ Icc 1 Q, ∑ a ∈ rowNumerators d, f d * g d a :=
    sum_congr rfl fun d hd => sum_congr rfl fun a _ => (eq₁ d a hd).symm
  have h := sum_mul_sq_le_sq_mul_sq ((Icc 1 Q).sigma (fun d => rowNumerators d))
    (fun i => f i.1) (fun i => g i.1 i.2)
  simp only [sum_sigma,eq₂,eq₃] at h
  rw [e]
  exact h

theorem rowGrouped_scaled (xp : 0 < X) (θ T t b : ℝ) :
    X * rowGrouped X T t ⌊X^θ⌋₊ b ^ 2 ≤
      rowWeightMoment ⌊X^θ⌋₊ b * minorForm X θ T t (primeSquare X) (primeSquare X) := by
  rw [← rowReducedEnergy_form,mul_left_comm (rowWeightMoment _ _)]
  exact mul_le_mul_of_nonneg_left (rowGrouped_square _ _ _ _ _) xp.le

/-! ### RowDuality -/

/-- This upper bound is independent of the residue chosen in each row. -/
def rowMinorBound (X T t : ℝ) (N q : ℕ) :=
  X^2 / q * ∑ j ∈ range q, ‖mainArcMinorCoeff X T t q j N‖

lemma rowMinorBound_valid (xp : 0 < X) (hq : 0 < q) (T t : ℝ) (N : ℕ) :
    0 ≤ rowMinorBound X T t N q ∧ mainArcMinorErrors T t X N q (rowMinorBound X T t N q) :=
  ⟨mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _),
    fun a _ => mainArcMinor_max hq xp T t a N⟩

lemma rowMinorBound_dual_identity (X θ T t b : ℝ) (w : ℕ → ℝ) (S : Finset ℕ) :
    (∑ n ∈ S, w n * rowError X θ b (rowMinorBound X T t) n) =
    X^2 * ∑ q ∈ moduli X θ, rowModWeight b q *
      ∑ j ∈ range q, ∑ n ∈ S, w n * ‖mainArcMinorCoeff X T t q j n‖ := by
  simp only [rowError,rowMinorBound,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
  unfold rowModWeight tau
  ring

/-- Duality proves the triangle inequality in the finite row space without
    interchanging an N-dependent maximum with the Fourier sum. -/
lemma rowMinorBound_dual (X θ T t b : ℝ) (w : ℕ → ℝ) (S : Finset ℕ) :
    (∑ n ∈ S, w n * rowError X θ b (rowMinorBound X T t) n) ≤
      √(∑ n ∈ S, w n^2) * (X^2 * rowGrouped X T t ⌊X^θ⌋₊ b) := by
  rw [rowMinorBound_dual_identity,mul_left_comm _ (X^2)]
  exact mul_le_mul_of_nonneg_left (rowGrouped_bessel X T t _ b w S) (sq_nonneg _)

lemma row_dual_squared {Y Z : ℝ} (hy : 0 ≤ Y) (h : Y ≤ √Y * Z) : Y ≤ Z^2 := by
  obtain e|p := hy.eq_or_lt
  · exact e.symm.le.trans (sq_nonneg Z)
  have hs := Real.sqrt_pos_of_pos p
  have hl : √Y ≤ Z := (mul_le_mul_iff_right₀ hs).mp (by rw [Real.mul_self_sqrt hy]; exact h)
  exact (Real.sq_sqrt hy).symm.le.trans (pow_le_pow_left₀ hs.le hl 2)

theorem rowMinorBound_square (X θ T t b : ℝ) (S : Finset ℕ) :
    (∑ n ∈ S, rowError X θ b (rowMinorBound X T t) n ^ 2) ≤
      (X^2 * rowGrouped X T t ⌊X^θ⌋₊ b)^2 := by
  refine row_dual_squared (sum_nonneg fun _ _ => sq_nonneg _) ?_
  simpa only [← sq] using rowMinorBound_dual X θ T t b
    (rowError X θ b (rowMinorBound X T t)) S

theorem rowMinorBound_reduction (xp : 0 < X) (θ T t b : ℝ) (S : Finset ℕ) :
    (∑ n ∈ S, rowError X θ b (rowMinorBound X T t) n ^ 2) ≤
      X^3 * (rowWeightMoment ⌊X^θ⌋₊ b * minorForm X θ T t (primeSquare X) (primeSquare X)) := by
  refine (rowMinorBound_square X θ T t b S).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rowGrouped_scaled xp θ T t b) (by positivity : 0 ≤ X^3))
  exact le_of_eq (by ring)

/-! ### RowEstimate -/

lemma row_log_gain (lg : 1 ≤ log X)
    (gain : (rowLossExponent b:ℝ) + 2*(A+2) ≤ G) :
    log X^(rowLossExponent b) * log X^(-G) ≤ ((log X^(A+2))^2)⁻¹ := by
  have lp : 0 < log X := by linarith
  rw [← rpow_natCast,← rpow_add lp,← Real.rpow_mul_natCast lp.le,← Real.rpow_neg lp.le]
  exact rpow_le_rpow_of_exponent_le lg (by push_cast; linarith)

lemma row_energy_gain {C : ℝ} (cp : 0 < C) (x1 : 1 ≤ X) (lg : 1 ≤ log X)
    (th : θ < 1/2) (gain : (rowLossExponent b:ℝ) + 2*(A+2) ≤ G)
    (form : minorForm X θ T t (primeSquare X) (primeSquare X) ≤ C * log X^(-G)) :
    rowWeightMoment ⌊X^θ⌋₊ b * minorForm X θ T t (primeSquare X) (primeSquare X) ≤
      (2^(rowLossExponent b) * C) * ((log X^(A+2))^2)⁻¹ := by
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have le : (⌊X^θ⌋₊:ℝ) ≤ X :=
    (Nat.floor_le (by positivity : 0 ≤ X^θ)).trans (rpow_le_self_of_one_le x1 (by linarith))
  refine (mul_le_mul_of_nonneg_left form (rowWeightMoment_nonneg _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (rowWeightMoment_log x1 lg le b) (by positivity : 0 ≤ C * log X^(-G))).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (row_log_gain lg gain) (by positivity)

theorem row_minor_estimate {C : ℝ} (cp : 0 < C) (x1 : 1 ≤ X) (lg : 1 ≤ log X)
    (th : θ < 1/2) (gain : (rowLossExponent b:ℝ) + 2*(A+2) ≤ G)
    (form : minorForm X θ T t (primeSquare X) (primeSquare X) ≤ C * log X^(-G)) :
    rowEstimate (mainArcMinorErrors T t) X θ b
      (√(2^(rowLossExponent b) * C) * X / log X^(A+2)) := by
  have xp : 0 < X := by linarith
  refine ⟨rowMinorBound X T t, fun N _ _ hq =>
    rowMinorBound_valid xp (mem_Icc.mp hq).1 T t N,?_⟩
  refine (rowMinorBound_reduction xp θ T t b (rows X)).trans ?_
  refine (mul_le_mul_of_nonneg_left (row_energy_gain cp x1 lg th gain form)
    (by positivity : 0 ≤ X^3)).trans_eq ?_
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

/-! ### RowOutcome -/

/-- Proposition (2) implies the weighted row estimate on the minor arcs.
    The width exponent P and the modulation interval remain unchanged. -/
theorem row_minor_of_minorGoal (th : θ < 1/2)
    (gain : (rowLossExponent b:ℝ) + 2*(A+2) ≤ G)
    (hm : MinorGoal θ G P) : MainArcMinorRowGoal θ A b P := by
  obtain ⟨C,cp,m⟩ := hm
  refine ⟨√(2^(rowLossExponent b) * C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    m] with X x1 lg hx
  intro T t ht
  exact row_minor_estimate cp x1 lg th gain (hx t ht)

/-- Combine the major estimate and the actual minor-arc reduction at the same P. -/
theorem row_full_of_minorGoal (tp : 0 ≤ θ) (th : θ < 1/2) (bp : 0 ≤ b) (ap : 0 ≤ A)
    (power : (mainArcExponent b:ℝ) + (A+2) ≤ P/2)
    (gain : (rowLossExponent b:ℝ) + 2*(A+2) ≤ G)
    (hm : MinorGoal θ G P) : FullRowGoal θ A b P :=
  mainArcFull_of_minor tp th bp ap power (row_minor_of_minorGoal th gain hm)

end

end GoldbachReview
end
