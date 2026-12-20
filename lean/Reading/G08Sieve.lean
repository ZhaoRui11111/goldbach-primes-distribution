import Conjectures.EmberEdisonNumberTheory.HalfIntegerPerron.AnalyticNumberTheory.DirichletLFunctions.CharacterSums
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletSeries.AnalyticNumberTheory.SieveMethods.DirichletPolynomials
import G07Boxes

/-! # 08　导子平均与大筛

在共同高度区间上控制每个盒的均方，对应式 (9)。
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
open scoped ArithmeticFunction.zeta

section

/-! ### IntegerSampling -/

def clockPoint (j : ℤ) := -(j:ℝ)*(π/16)
def boundaryPoint (J k : ℕ) : ℝ := ((k:ℝ)-J-1/2)*(π/16)

def sampleEnergy (f d : ℝ → ℂ) (t : ℝ) := ‖f t‖^2+‖d t‖^2

variable {f d : ℝ → ℂ}

lemma sampleEnergy_cont (fc : Continuous f) (dc : Continuous d) :
    Continuous (sampleEnergy f d) :=
  (fc.norm.pow 2).add (dc.norm.pow 2)

lemma local_sample (h : ∀ t, HasDerivAt f (d t) t) (dc : Continuous d) (x : ℝ) :
    ‖f x‖^2 ≤ 8 * ∫ t in (x-π/16/2)..(x+π/16/2), sampleEnergy f d t := by
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have p : 0 < π/16 := by positivity
  have u : (π/16)⁻¹ ≤ 7 := (inv_le_iff_one_le_mul₀ p).mpr (by linarith [pi_gt_three])
  have m := gallagher_sobolev_sq_midpoint (f:=f) (f':=d) (x:=x) p
    (fun t _ => h t) dc.continuousOn
  refine m.trans ?_
  have c₁ : Continuous (fun t => (π/16)⁻¹ * ‖f t‖^2) := (continuous_const (y:=(π/16)⁻¹)).mul (fc.norm.pow 2)
  have c₂ : Continuous (fun t => ‖f t‖ * ‖d t‖) := fc.norm.mul dc.norm
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
    ((c₁.add c₂).intervalIntegrable _ _)
    ((continuous_const.mul (sampleEnergy_cont fc dc)).intervalIntegrable _ _)
  intro t _
  change (π/16)⁻¹*‖f t‖^2 + ‖f t‖*‖d t‖ ≤ 8*(‖f t‖^2+‖d t‖^2)
  nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg ‖f t‖),
    sq_nonneg (‖f t‖-‖d t‖),sq_nonneg ‖d t‖]

lemma clock_reindex (g : ℤ → ℝ) (J : ℕ) :
    (∑ j ∈ Icc (-(J:ℤ)) J, g j) = ∑ k ∈ range (2*J+1), g ((J:ℤ)-k) := by
  symm
  refine sum_bij' (fun k _ => (J:ℤ)-k) (fun j _ => ((J:ℤ)-j).toNat)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
  · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
  · intro k _; omega
  · intro j hj; rw [mem_Icc] at hj; omega

theorem integer_sampling (h : ∀ t, HasDerivAt f (d t) t) (dc : Continuous d)
    {J : ℕ} (hj : 1 ≤ J) :
    (∑ j ∈ Icc (-(J:ℤ)) J, ‖f (clockPoint j)‖^2) ≤
      8 * ∫ t in (-(J:ℝ))..J, sampleEnergy f d t := by
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have ec := sampleEnergy_cont fc dc
  have jt : (1:ℝ) ≤ J := by exact_mod_cast hj
  have pl := pi_pos
  have pu := pi_lt_four
  have c : boundaryPoint J (2*J+1) = ((J:ℝ)+1/2)*(π/16) := by
    unfold boundaryPoint
    push_cast
    ring
  have l : boundaryPoint J 0 = -(((J:ℝ)+1/2)*(π/16)) := by
    unfold boundaryPoint
    push_cast
    ring
  have sub : ((J:ℝ)+1/2)*(π/16) ≤ J := by nlinarith
  have pos : 0 ≤ ((J:ℝ)+1/2)*(π/16) := by positivity
  rw [clock_reindex]
  calc
    _ ≤ ∑ k ∈ range (2*J+1),
        8 * ∫ t in (boundaryPoint J k)..(boundaryPoint J (k+1)), sampleEnergy f d t := by
      refine sum_le_sum fun k _ => ?_
      have a := local_sample h dc (clockPoint ((J:ℤ)-k))
      have u : clockPoint ((J:ℤ)-k)-π/16/2 = boundaryPoint J k := by
        unfold clockPoint boundaryPoint; push_cast; ring
      have v : clockPoint ((J:ℤ)-k)+π/16/2 = boundaryPoint J (k+1) := by
        unfold clockPoint boundaryPoint; push_cast; ring
      rwa [u,v] at a
    _ ≤ _ := by
      rw [← mul_sum,intervalIntegral.sum_integral_adjacent_intervals
        (a:=boundaryPoint J) (n:=2*J+1) (f:=sampleEnergy f d)
        (fun _ _ => ec.intervalIntegrable _ _),c,l]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval (by linarith) (by linarith) sub
          (Filter.Eventually.of_forall fun t => add_nonneg (sq_nonneg _) (sq_nonneg _))
          (ec.intervalIntegrable _ _)) (by norm_num)

end

section
variable {q J N Q : ℕ}

/-! ### ShiftedSeries -/

def logTwist (x t : ℝ) := Complex.exp (((x*t:ℝ):ℂ)*Complex.I)
def shifted (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (Y t : ℝ) :=
  ∑ n ∈ Icc 1 N, a n * χ n * logTwist (Y-log n) t
def slopeCoeffs (a : ℕ → ℂ) (Y : ℝ) (n : ℕ) :=
  a n * (((Y-log n:ℝ):ℂ)*Complex.I)

def arithSample (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (j : ℤ) :=
  ∑ n ∈ Icc 1 N, a n * χ n * e (log n/32*j)

lemma logTwist_add (x y t : ℝ) :
    logTwist (x+y) t = logTwist x t * logTwist y t := by
  simp only [logTwist,add_mul,Complex.ofReal_add,Complex.exp_add]

lemma logTwist_norm (x t : ℝ) : ‖logTwist x t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma logTwist_cpow {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    logTwist (-log n) t = (n:ℂ)^(-(Complex.I*(t:ℂ))) := by
  rw [logTwist,Complex.cpow_def_of_ne_zero (by exact_mod_cast (by omega : n ≠ 0))]
  have e : Complex.log (n:ℂ) = ↑(log (n:ℝ)) := by
    rw [Complex.ofReal_log (by positivity),Complex.ofReal_natCast]
  rw [e]
  push_cast
  congr 1
  ring

lemma logTwist_sample (n : ℕ) (j : ℤ) :
    logTwist (-log n) (clockPoint j) = e (log n/32*j) := by
  unfold clockPoint logTwist e
  push_cast
  congr 1
  ring

lemma shifted_shift (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (Y t : ℝ) :
    ‖shifted a N χ Y t‖ = ‖shifted a N χ 0 t‖ := by
  have e : shifted a N χ Y t = logTwist Y t * shifted a N χ 0 t := by
    rw [shifted,shifted,mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [zero_sub,sub_eq_add_neg,logTwist_add]
    ring
  rw [e,norm_mul,logTwist_norm,one_mul]

lemma shifted_sample (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (Y : ℝ) (j : ℤ) :
    ‖shifted a N χ Y (clockPoint j)‖ = ‖arithSample a N χ j‖ := by
  rw [shifted_shift]
  simp only [shifted,arithSample,zero_sub,logTwist_sample]

lemma shifted_cont (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (Y : ℝ) :
    Continuous (shifted a N χ Y) := by
  unfold shifted logTwist
  fun_prop

lemma shifted_deriv (a : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (Y t : ℝ) :
    HasDerivAt (shifted a N χ Y) (shifted (slopeCoeffs a Y) N χ Y t) t := by
  apply HasDerivAt.fun_sum (u:=Icc 1 N)
    (A:=fun n x => a n*χ n*logTwist (Y-log n) x)
    (A':=fun n => slopeCoeffs a Y n * χ n * logTwist (Y-log n) t)
  intro n _
  have l : HasDerivAt (fun x => (Y-log n)*x) (Y-log n) t := by
    simpa using (hasDerivAt_id' t).const_mul (Y-log n)
  have ht := ((l.ofReal_comp.mul_const Complex.I).cexp).const_mul (a n*χ n)
  convert ht using 1
  · rfl
  unfold slopeCoeffs logTwist
  ring

def meanTime (a : ℕ → ℂ) (N J : ℕ) (χ : DirichletCharacter ℂ q) :=
  ∫ t in (-(J:ℝ))..J, ‖shifted a N χ 0 t‖^2

theorem sample_to_mean (a : ℕ → ℂ) (N : ℕ) (hj : 1 ≤ J)
    (χ : DirichletCharacter ℂ q) (Y : ℝ) :
    (∑ j ∈ Icc (-(J:ℤ)) J, ‖arithSample a N χ j‖^2) ≤
      8*(meanTime a N J χ + meanTime (slopeCoeffs a Y) N J χ) := by
  have t := integer_sampling (shifted_deriv a N χ Y) (shifted_cont _ _ _ _) hj
  simp only [shifted_sample,sampleEnergy] at t
  have u : Continuous (fun t => ‖shifted a N χ Y t‖^2) := (shifted_cont _ _ _ _).norm.pow 2
  have v : Continuous (fun t => ‖shifted (slopeCoeffs a Y) N χ Y t‖^2) :=
    (shifted_cont _ _ _ _).norm.pow 2
  rw [intervalIntegral.integral_add (u.intervalIntegrable _ _) (v.intervalIntegrable _ _)] at t
  simp only [shifted_shift a N χ Y,shifted_shift (slopeCoeffs a Y) N χ Y] at t
  exact t

/-! ### ConductorSieve -/

def lineMass (a : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Icc 1 N, ‖a n‖^2

def totalMean (a : ℕ → ℂ) (N J Q : ℕ) :=
  ∑ q ∈ Icc 1 Q, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
    (fun χ => χ.IsPrimitive), meanTime a N J χ

def allConductors (a : ℕ → ℂ) (N J Q : ℕ) :=
  ∑ q ∈ Icc 1 Q, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
    (fun χ => χ.IsPrimitive), ∑ j ∈ Icc (-(J:ℤ)) J, ‖arithSample a N χ j‖^2

lemma totalMean_bound (a : ℕ → ℂ) (N Q : ℕ) (hj : 1 ≤ J) :
    totalMean a N J Q ≤ π^3*((N:ℝ)+Q^2*(J:ℝ))*lineMass a N := by
  have jp : 0 < (J:ℝ) := by exact_mod_cast hj
  refine le_trans (le_of_eq ?_) (hybrid_large_sieve_unweighted a N Q jp)
  refine sum_congr rfl fun q _ => sum_congr rfl fun χ _ => ?_
  rw [meanTime]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold shifted
  congr 2
  refine sum_congr rfl fun n hn => ?_
  rw [zero_sub,logTwist_cpow (mem_Icc.mp hn).1]

lemma slope_mass (a : ℕ → ℂ) {Y R : ℝ}
    (band : ∀ n ∈ Icc 1 N, a n ≠ 0 → |Y-log n| ≤ R) :
    lineMass (slopeCoeffs a Y) N ≤ R^2 * lineMass a N := by
  rw [lineMass,lineMass,mul_sum]
  refine sum_le_sum fun n hn => ?_
  by_cases z : a n = 0
  · simp [slopeCoeffs,z]
  rw [slopeCoeffs,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (band n hn z) 2)
    (sq_nonneg _)

theorem conductor_sampling (a : ℕ → ℂ) (N Q : ℕ) (hj : 1 ≤ J) (Y : ℝ) :
    allConductors a N J Q ≤ 8*(totalMean a N J Q + totalMean (slopeCoeffs a Y) N J Q) := by
  rw [totalMean,totalMean,← sum_add_distrib,mul_sum,allConductors]
  refine sum_le_sum fun q _ => ?_
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun χ _ => sample_to_mean a N hj χ Y

/-- The second inequality of (6) at the manuscript's actual integer
    heights. Centering log n avoids a log N loss in differentiation. -/
theorem conductor_sieve (a : ℕ → ℂ) (Q : ℕ) (hj : 1 ≤ J) {Y R : ℝ}
    (band : ∀ n ∈ Icc 1 N, a n ≠ 0 → |Y-log n| ≤ R) :
    allConductors a N J Q ≤ 8*π^3*(1+R^2)*((N:ℝ)+Q^2*(J:ℝ))*lineMass a N := by
  have t := totalMean_bound a N Q hj
  have u := (totalMean_bound (slopeCoeffs a Y) N Q hj).trans
    (mul_le_mul_of_nonneg_left (slope_mass a band) (by positivity))
  exact (conductor_sampling a N Q hj Y).trans
    ((mul_le_mul_of_nonneg_left (add_le_add t u) (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))

def commonCoeffs (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff)
    (n : ℕ) : ℂ := boxArith s k f c n

theorem common_box_sieve {s : Finset ℕ} (hs : s.card ≤ 10) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) (Q : ℕ) (hj : 1 ≤ J)
    (big : boxCap s k ≤ N) :
    (∑ q ∈ Icc 1 Q, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.IsPrimitive), ∑ j ∈ Icc (-(J:ℤ)) J,
        ‖∏ i ∈ s, (packets c f k i).eval (Additive.ofMul χ,j)‖^2) ≤
      8*π^3*(1+(10*log 2)^2)*((N:ℝ)+Q^2*(J:ℝ))*lineMass (commonCoeffs s k f c) N := by
  refine le_trans (le_of_eq ?_) (conductor_sieve (commonCoeffs s k f c) Q hj
    (Y:=log (volumeScale s k)) ?_)
  · refine sum_congr rfl fun q _ => sum_congr rfl fun χ _ => sum_congr rfl fun j _ => ?_
    rw [← box_transform (N:=N) _ big,sampleTransform,weightedSum_apply,arithSample]
    simp only [commonCoeffs,phase,wave,ch,mul_assoc]
    rfl
  intro n hn nz
  rw [abs_sub_comm]
  exact box_log (c:=c) (f:=f) hs (mem_Icc.mp hn).1 (by simpa [commonCoeffs] using nz)

end

section

/-! ### PrimitiveSource -/

abbrev Source := Σ q : ℕ, DirichletCharacter ℂ q
abbrev SourcePoint := Source × ℤ
def originValue (s : Source) (n : ℕ) := s.2 n
def sourcePhase (n : ℕ) (z : SourcePoint) := originValue z.1 n * e (log n / 32 * z.2)

structure ValidSource (s : Source) (D : ℝ) : Prop where
  positive : 1 ≤ s.1
  bound : (s.1:ℝ) ≤ 2*D
  prim : s.2.IsPrimitive

structure SourceBox (W : Finset SourcePoint) (J : ℕ) (D : ℝ) : Prop where
  d1 : 1 ≤ D
  j1 : 1 ≤ J
  valid : ∀ z ∈ W, ValidSource z.1 D
  height : ∀ z ∈ W, |(z.2:ℝ)| ≤ J

variable {q r m : ℕ} {s t : Source} {D : ℝ}

def raised (s : Source) {m : ℕ} (h : s.1 ∣ m) := DirichletCharacter.changeLevel h s.2

theorem primitive_unique [NeZero m] (p : s.2.IsPrimitive) (u : t.2.IsPrimitive)
    (hs : s.1 ∣ m) (ht : t.1 ∣ m) (e : raised s hs = raised t ht) : s = t := by
  have c := congrArg DirichletCharacter.conductor e
  unfold raised at c
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    show s.2.conductor = s.1 from p,show t.2.conductor = t.1 from u] at c
  rcases s with ⟨q,χ⟩
  rcases t with ⟨r,ψ⟩
  change q = r at c
  subst r
  have h : χ = ψ := DirichletCharacter.changeLevel_injective hs e
  rw [h]

def sourceRatio (s t : Source) : DirichletCharacter ℂ (s.1*t.1) :=
  raised s (Nat.dvd_mul_right _ _) * (raised t (Nat.dvd_mul_left _ _))⁻¹

lemma raised_nat (a : Source) {m n : ℕ} (hm : a.1 ∣ m) (h : n.Coprime m) :
    raised a hm n = originValue a n := by
  have e := DirichletCharacter.changeLevel_eq_cast_of_dvd a.2 hm (ZMod.unitOfCoprime n h)
  rw [ZMod.coe_unitOfCoprime,ZMod.cast_natCast hm] at e
  exact e

lemma sourceRatio_value (s t : Source) (n : ℕ) :
    sourceRatio s t n = originValue s n * conj (originValue t n) := by
  by_cases h : n.Coprime (s.1*t.1)
  · rw [sourceRatio,MulChar.mul_apply,← star_char_apply,Complex.star_def,
      raised_nat _ _ h,raised_nat _ _ h]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  unfold originValue
  rw [Nat.coprime_mul_iff_right,not_and_or] at h
  rcases h with h|h
  · rw [s.2.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp h),zero_mul]
  · rw [t.2.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp h),map_zero,mul_zero]

theorem source_cancellation (a : ValidSource s D) (b : ValidSource t D) (d : 1 ≤ D)
    (ne : s ≠ t) (L N : ℕ) :
    ‖∑ n ∈ Ioc L N, originValue s n * conj (originValue t n)‖ ≤ 16*D*log (2*D) := by
  have pos : 1 ≤ s.1*t.1 := Nat.mul_pos a.positive b.positive
  let : NeZero (s.1*t.1) := ⟨by omega⟩
  have np : sourceRatio s t ≠ 1 := by
    intro e
    exact ne (primitive_unique a.prim b.prim (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
      (mul_inv_eq_one.mp e))
  have two : 2 ≤ s.1*t.1 := by
    by_contra! h
    exact np (DirichletCharacter.level_one' _ (by omega))
  have up : ((s.1*t.1:ℕ):ℝ) ≤ (2*D)^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul a.bound b.bound (by positivity) (by linarith)
  have mp : (1:ℝ) ≤ (s.1*t.1:ℕ) := by exact_mod_cast pos
  have sqb := sqrt_le_sqrt up
  rw [sqrt_sq (by linarith)] at sqb
  have lb := log_le_log (by linarith) up
  rw [log_pow,Nat.cast_ofNat] at lb
  have t₁ := AnalyticNumberTheory.DirichletLFunctions.polya_vinogradov_Ioc two np L N
  simp only [sourceRatio_value] at t₁
  have p := log_nonneg mp
  exact t₁.trans ((mul_le_mul (mul_le_mul_of_nonneg_left sqb (by norm_num : (0:ℝ) ≤ 4))
    lb p (by linarith)).trans_eq (by ring))

end

section

/-! ### OffDiagonal -/

lemma e_lipschitz (x y : ℝ) : ‖e x - e y‖ ≤ 16 * |x-y| := by
  rw [show e x - e y = e y * (e (x-y)-1) by
    rw [mul_sub,← e_add,add_sub_cancel,mul_one],norm_mul,norm_e,one_mul]
  let z : ℂ := 2*↑π*↑(x-y)*Complex.I
  have h : ‖z‖ ≤ 8*|x-y| := by
    unfold z
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg pi_pos.le,
      Real.norm_eq_abs]
    norm_num
    exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _)
  by_cases b : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le b).trans (by linarith)
  · refine (norm_sub_le ..).trans ?_
    rw [norm_one,norm_e]
    linarith

def wind (j : ℤ) (n : ℕ) := e (log n/32*j)

lemma wind_step (j : ℤ) {n : ℕ} (hn : 0 < n) :
    ‖wind j (n+1) - wind j n‖ ≤
      (log ((n+1:ℕ):ℝ)-log n) * (|(j:ℝ)|/2) := by
  have d : 0 ≤ log ((n+1:ℕ):ℝ)-log n :=
    sub_nonneg.mpr (log_le_log (by positivity) (by simp))
  unfold wind
  refine (e_lipschitz _ _).trans_eq ?_
  rw [← sub_mul,abs_mul,← sub_div,abs_div,abs_of_nonneg d,abs_of_nonneg (by norm_num)]
  ring

lemma wind_variation {L N J : ℕ} (lp : 0 < L) (ln : L ≤ N)
    (width : log N-log L ≤ 16) {j : ℤ} (jp : |(j:ℝ)| ≤ 2*J) :
    (∑ i ∈ Ico L N, ‖wind j (i+1)-wind j i‖) ≤ 16*(J:ℝ) := by
  refine (sum_le_sum (s:=Ico L N) (fun i hi => wind_step j (lp.trans_le
    (mem_Ico.mp hi).1))).trans ?_
  rw [← sum_mul,sum_Ico_sub (fun n : ℕ => log (n:ℝ)) ln]
  exact mul_le_mul width (by linarith) (by positivity) (by norm_num)

variable {s t : Source} {D : ℝ}

def crossTerm (s t : Source) (n : ℕ) :=
  if n = 0 then 0 else originValue s n * conj (originValue t n)

lemma cross_prefix (a : ValidSource s D) (b : ValidSource t D) (d : 1 ≤ D)
    (ne : s ≠ t) (n : ℕ) :
    ‖∑ i ∈ range n, crossTerm s t i‖ ≤ 16*D*log (2*D) := by
  have h : (∑ i ∈ range n, crossTerm s t i) =
      ∑ i ∈ Ioc 0 (n-1), originValue s i * conj (originValue t i) := by
    rw [← sum_filter_of_ne (s:=range n) (f:=crossTerm s t) (p:=fun i => i ≠ 0)
      (by intro i _ hi z; simp [crossTerm,z] at hi)]
    refine sum_congr ?_ ?_
    · ext i; simp only [mem_filter,mem_range,mem_Ioc]; omega
    · intro i hi
      unfold crossTerm; rw [ite_eq_right (mem_Ioc.mp hi).1.ne']
  rw [h]
  exact source_cancellation a b d ne _ _

lemma cross_abel (a : ValidSource s D) (b : ValidSource t D) (d : 1 ≤ D)
    (ne : s ≠ t) {L N J : ℕ} (lp : 0 < L) (ln : L ≤ N)
    (width : log N-log L ≤ 16) {j : ℤ} (jp : |(j:ℝ)| ≤ 2*J) :
    ‖∑ i ∈ Icc L N, wind j i * crossTerm s t i‖ ≤
      (2+16*(J:ℝ))*(16*D*log (2*D)) := by
  let C := 16*D*log (2*D)
  have dp : 0 < D := by linarith
  have lg := log_nonneg (by linarith : 1 ≤ 2*D)
  have cp : 0 ≤ C := by unfold C; positivity
  have u (m n : ℕ) : ‖wind j m * ∑ i ∈ range n, crossTerm s t i‖ ≤ C := by
    rw [norm_mul,wind,norm_e,one_mul]
    exact cross_prefix a b d ne n
  have rem :
      ‖∑ i ∈ Ico L N, (wind j (i+1)-wind j i) * ∑ m ∈ range (i+1), crossTerm s t m‖ ≤
        16*(J:ℝ)*C := by
    refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (wind_variation lp ln width jp) cp))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (cross_prefix a b d ne _) (norm_nonneg _)
  have h := sum_Ico_by_parts (wind j) (crossTerm s t) (Nat.lt_succ_of_le ln)
  simp only [smul_eq_mul] at h
  rw [show Icc L N = Ico L (N+1) by ext; simp,h]
  refine (norm_sub_le ..).trans ((add_le_add
    ((norm_sub_le ..).trans (add_le_add (u _ _) (u _ _))) rem).trans_eq ?_)
  unfold C
  ring

lemma source_product (x y : SourcePoint) {n : ℕ} (hn : 0 < n) :
    sourcePhase n x * conj (sourcePhase n y) =
      wind (x.2-y.2) n * crossTerm x.1 y.1 n := by
  rw [sourcePhase,sourcePhase,map_mul,crossTerm,ite_eq_right hn.ne',wind,
    Int.cast_sub,mul_sub,sub_eq_add_neg,e_add,e_neg,Complex.star_def]
  ring

theorem off_block {W : Finset SourcePoint} {J L N : ℕ} (b : SourceBox W J D)
    (lp : 0 < L) (ln : L ≤ N) (width : log N-log L ≤ 16)
    {x y : SourcePoint} (hx : x ∈ W) (hy : y ∈ W) (ne : x.1 ≠ y.1) :
    ‖∑ n ∈ Icc L N, sourcePhase n x * conj (sourcePhase n y)‖ ≤
      288*D*J*log (2*D) := by
  have jp : |((x.2-y.2:ℤ):ℝ)| ≤ 2*J := by
    rw [Int.cast_sub]
    exact (abs_sub ..).trans (by linarith [b.height x hx,b.height y hy])
  have rw₁ := sum_congr (s₁:=Icc L N) rfl (fun n hn =>
    source_product x y (lp.trans_le (mem_Icc.mp hn).1))
  rw [rw₁]
  refine (cross_abel (b.valid x hx) (b.valid y hy) b.d1 ne lp ln width jp).trans ?_
  have d := b.d1
  have j : (1:ℝ) ≤ J := by exact_mod_cast b.j1
  have lg := log_nonneg (by linarith : 1 ≤ 2*D)
  exact (mul_le_mul_of_nonneg_right (show 2+16*(J:ℝ) ≤ 18*J by linarith)
    (by positivity : 0 ≤ 16*D*log (2*D))).trans_eq (by ring)

end

section
variable {α β γ : Type*}

/-! ### BlockDuality -/

def gramEntry (I : Finset α) (t : α → β → ℂ) (c : β → ℂ) (x y : β) :=
  (c x * conj (c y) * ∑ n ∈ I, t n x * conj (t n y)).re

lemma gram_identity (I : Finset α) (W : Finset β) (t : α → β → ℂ) (c : β → ℂ) :
    (∑ n ∈ I, ‖∑ x ∈ W, c x*t n x‖^2) =
    ∑ x ∈ W, ∑ y ∈ W, gramEntry I t c x y := by
  have one (n : α) : ‖∑ x ∈ W, c x*t n x‖^2 =
      ∑ x ∈ W, ∑ y ∈ W, (c x*conj (c y)*(t n x*conj (t n y))).re := by
    rw [← Complex.ofReal_re (‖∑ x ∈ W, c x*t n x‖^2),
      Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul_sum,Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul]
    congr 1
    ring
  simp_rw [one]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [gramEntry,mul_sum,Complex.re_sum]

lemma gram_split (W : Finset β) (g : β → γ) (A : β → β → ℝ) :
    (∑ x ∈ W, ∑ y ∈ W, A x y) =
      (∑ v ∈ W.image g, ∑ x ∈ W with g x = v, ∑ y ∈ W with g y = v, A x y) +
      ∑ x ∈ W, ∑ y ∈ W with g y ≠ g x, A x y := by
  have h (x : β) : (∑ y ∈ W, A x y) =
      (∑ y ∈ W with g y = g x, A x y) + ∑ y ∈ W with g y ≠ g x, A x y :=
    (sum_filter_add_sum_filter_not W (fun y => g y = g x) (A x)).symm
  simp_rw [h]
  rw [sum_add_distrib]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g:=g) (t:=W.image g)
    (fun x (hx : x ∈ W) => mem_image_of_mem g hx)]
  refine sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]

theorem block_sampling {I : Finset α} {W : Finset β} {t : α → β → ℂ} {g : β → γ}
    {P R : ℝ} (rp : 0 ≤ R)
    (diag : ∀ v ∈ W.image g, Sampling I t (W.filter fun x => g x = v) P)
    (off : ∀ x ∈ W, ∀ y ∈ W, g x ≠ g y →
      ‖∑ n ∈ I, t n x * conj (t n y)‖ ≤ R) :
    Sampling I t W (P+W.card*R) := by
  intro c
  rw [gram_identity,gram_split W g,add_mul]
  refine add_le_add ?_ ?_
  · rw [← sum_fiberwise_of_maps_to (g:=g) (t:=W.image g)
      (fun x (hx : x ∈ W) => mem_image_of_mem g hx) (fun x => ‖c x‖^2),mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [← gram_identity]
    exact diag v hv c
  calc
    _ ≤ ∑ x ∈ W, ∑ y ∈ W, ‖c x‖ * ‖c y‖ * R := by
      refine sum_le_sum fun x hx => ?_
      refine (sum_le_sum (g:=fun y => ‖c x‖ * ‖c y‖ * R) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
      intro y hy
      obtain ⟨m,d⟩ := mem_filter.mp hy
      unfold gramEntry
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (off x hx y m (Ne.symm d)) (by positivity)
    _ = (∑ x ∈ W, ‖c x‖)^2*R := by
      rw [sq,sum_mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => (sum_mul ..).symm
    _ ≤ _ := by
      have cs := sum_mul_sq_le_sq_mul_sq W (fun _ => (1:ℝ)) (fun x => ‖c x‖)
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
      exact (mul_le_mul_of_nonneg_right cs rp).trans_eq (by ring)

end

section
variable {J L N : ℕ} {D : ℝ} {W : Finset SourcePoint}

/-! ### SparseSieve -/

lemma interval_support (lp : 0 < L) (ln : L ≤ N) (width : log N-log L ≤ 16) :
    Support 1 (Icc L N) N := by
  have p : 0 < (L:ℝ) := by positivity
  have np : 0 < N := by omega
  refine ⟨by positivity,fun n hn => ⟨lp.trans_le (mem_Icc.mp hn).1,
    Nat.cast_le.mpr (mem_Icc.mp hn).2,Nat.coprime_one_right _⟩,?_⟩
  have logs (n : ℕ) (hn : n ∈ Icc L N) :
      0 < (n:ℝ) ∧ log L ≤ log n ∧ log n ≤ log N := by
    have a := Nat.cast_le (α:=ℝ) |>.mpr (mem_Icc.mp hn).1
    exact ⟨p.trans_le a,log_le_log p a,log_le_log (p.trans_le a)
      (Nat.cast_le.mpr (mem_Icc.mp hn).2)⟩
  intro n hn m hm
  obtain ⟨u,v,z⟩ := logs n hn
  obtain ⟨r,t,y⟩ := logs m hm
  rw [log_div u.ne' r.ne']
  exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩

def atHeight (x : SourcePoint) : Sample 1 := (0,x.2)

lemma source_diagonal (b : SourceBox W J D) (u : Support 1 (Icc L N) N)
    (s : Source) :
    Sampling (Icc L N) sourcePhase (W.filter fun z => z.1 = s) (2*J+1+32*(N:ℝ)) := by
  intro c
  let V := W.filter fun z => z.1 = s
  let T := V.image atHeight
  let g (z : Sample 1) := c (s,z.2)
  have lift (z : SourcePoint) (hz : z ∈ V) : (s,(atHeight z).2) = z :=
    Prod.ext (mem_filter.mp hz).2.symm rfl
  have inj : Set.InjOn atHeight (↑V) := by
    intro y hy z hz eq
    exact (lift _ hy).symm.trans ((congrArg (fun t : Sample 1 => (s,t.2)) eq).trans (lift _ hz))
  have height : Heights T J := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    have h := _root_.abs_le.mp (b.height z (mem_filter.mp hz).1)
    change -(J:ℤ) ≤ z.2 ∧ z.2 ≤ J
    exact_mod_cast h
  have m := mixedSampling (Icc L N) (fun n : ℕ => (n : ZMod 1))
    (fun n => log (n:ℝ)/32) height u.spaced g
  have e₁ : (∑ z ∈ T, ‖g z‖^2) = ∑ z ∈ V, ‖c z‖^2 := by
    unfold T
    rw [sum_image inj]
    exact sum_congr rfl fun z hz => by unfold g; rw [lift _ hz]
  rw [e₁,inv_inv,Nat.totient_one,Nat.cast_one,mul_one,div_one,← add_assoc] at m
  refine le_trans (sum_le_sum ?_) m
  intro n _
  have e₂ : (∑ z ∈ V, c z * sourcePhase n z) =
      originValue s n * ∑ z ∈ T, g z * wave (n:ZMod 1) (log n/32) z := by
    unfold T
    rw [sum_image inj,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have h₁ : ch (atHeight z) (n:ZMod 1) = 1 := by
      rw [Subsingleton.elim (n:ZMod 1) 1,map_one]
    have h₂ : z.1 = s := (mem_filter.mp hz).2
    have h₃ : g (atHeight z) = c z := congrArg c (lift _ hz)
    rw [h₃,wave,h₁,sourcePhase,h₂]
    change _ = originValue s n * (c z * (1 * e (log n/32*z.2)))
    ring
  rw [e₂,norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (s.2.norm_le_one _)) 2

def sparseCost (N J : ℕ) (D : ℝ) (W : Finset SourcePoint) :=
  2*(J:ℝ)+1+32*N+W.card*(288*D*J*log (2*D))

theorem sparse_sieve (b : SourceBox W J D) (lp : 0 < L) (ln : L ≤ N)
    (width : log N-log L ≤ 16) (a : ℕ → ℂ) :
    (∑ z ∈ W, ‖∑ n ∈ Icc L N, a n * sourcePhase n z‖^2) ≤
      sparseCost N J D W * ∑ n ∈ Icc L N, ‖a n‖^2 := by
  have u := interval_support lp ln width
  have dp := b.d1
  have lg := log_nonneg (by linarith : 1 ≤ 2*D)
  apply transposeSampling (by unfold sparseCost; positivity)
  refine block_sampling (g:=Prod.fst) (by positivity) ?_ (fun _ hx _ hy => off_block b lp ln width hx hy)
  intro s _
  convert source_diagonal b u s using 1
  ext z
  simp

end

section

/-! ### CommonMass -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

variable {q N : ℕ}

variable {C : ℝ}

lemma piece_all (p : Factors 1 s (packets c f k) (lengths k) C)
    {i : ℕ} (hi : i ∈ s) (n : ℕ) : ‖(c.piece (f i) (k i) n:ℂ)‖ ≤ C := by
  rw [← c.packet_exact]
  split
  · rename_i h
    exact p.coeff i hi n h
  · rw [norm_zero]
    exact zero_le_one.trans p.c1

lemma common_majorant (p : Factors 1 s (packets c f k) (lengths k) C) {t : Finset ℕ}
    (sub : t ⊆ s) (hn : 0 < n) :
    ‖commonCoeffs t k f c n‖ ≤ (C*tau n)^t.card := by
  have cp : 0 ≤ C := zero_le_one.trans p.c1
  induction t using Finset.induction_on generalizing n with
  | empty =>
    simp only [commonCoeffs,boxArith,prod_empty,card_empty,pow_zero,ArithmeticFunction.one_apply]
    split <;> simp
  | @insert i t hi ih =>
    have m := sub (mem_insert_self i t)
    have st := (subset_insert i t).trans sub
    rw [commonCoeffs,boxArith,prod_insert hi,ArithmeticFunction.mul_apply,
      Complex.ofReal_sum,card_insert_of_notMem hi,pow_succ]
    calc
      _ ≤ ∑ _x ∈ n.divisorsAntidiagonal, C*(C*tau n)^t.card := by
        refine norm_sum_le_of_le _ fun x hx => ?_
        have e := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have dv : x.2 ∣ n := ⟨x.1,by rw [mul_comm,e]⟩
        have b : 0 < x.2 := Nat.pos_of_dvd_of_pos dv hn
        have h := (ih st b).trans (pow_le_pow_left₀
          (mul_nonneg cp (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left (tau_mono dv hn) cp) _)
        rw [Complex.ofReal_mul,norm_mul]
        exact mul_le_mul (piece_all p m _) h (norm_nonneg _) cp
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,← Nat.map_div_left_divisors,card_map]
        unfold tau
        ring

def divisorLoss (C : ℝ) (N : ℕ) := C^20*(1+log N)^(2^20-1:ℕ)

theorem common_mass (p : Factors 1 s (packets c f k) (lengths k) C)
    {t : Finset ℕ} (sub : t ⊆ s) (N : ℕ) :
    lineMass (commonCoeffs t k f c) N ≤ (N:ℝ)*divisorLoss C N := by
  have small := (card_le_card sub).trans p.small
  have h := LixiangAnalyticNumberTheory.DivisorProblems.sum_card_divisors_pow_le 20 N
  calc
    _ ≤ ∑ n ∈ Icc 1 N, C^20*(tau n)^20 := by
      refine sum_le_sum fun n hn => ?_
      have nz : 0 < n := (mem_Icc.mp hn).1
      have d : 1 ≤ tau n := by
        have r : 1 ≤ n.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr nz.ne'⟩
        unfold tau; exact_mod_cast r
      have u := (common_majorant p sub nz).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le p.c1 d) small)
      exact (pow_le_pow_left₀ (norm_nonneg _) u 2).trans_eq (by rw [← pow_mul,mul_pow])
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C^20)).trans_eq ?_
      exact mul_left_comm _ _ _

end

section

/-! ### CommonInterval -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

variable {q N : ℕ}

def firstIndex (s : Finset ℕ) (k : ℕ → ℕ) := ⌈volumeScale s k / 2^s.card⌉₊
def lastIndex (s : Finset ℕ) (k : ℕ → ℕ) := ⌈boxCap s k⌉₊

lemma first_pos (s : Finset ℕ) (k : ℕ → ℕ) : 0 < firstIndex s k :=
  Nat.ceil_pos.mpr (div_pos (zero_lt_one.trans_le (volume_one _ _)) (by positivity))

lemma endpoints (s : Finset ℕ) (k : ℕ → ℕ) : firstIndex s k ≤ lastIndex s k := by
  have p := zero_le_one.trans (volume_one s k)
  have t : 1 ≤ (2:ℝ)^s.card := one_le_pow₀ (by norm_num)
  exact Nat.ceil_mono ((div_le_self p t).trans (le_mul_of_one_le_left p t))

lemma last_le_cap (s : Finset ℕ) (k : ℕ → ℕ) :
    (lastIndex s k:ℝ) ≤ 2*boxCap s k := by
  have p := cap_ge s k
  exact (Nat.ceil_lt_add_one (zero_le_one.trans p)).le.trans (by linarith)

lemma last_scale (hs : s.card ≤ 10) (k : ℕ → ℕ) :
    (lastIndex s k:ℝ) ≤ 2048*volumeScale s k := by
  have p := zero_le_one.trans (volume_one s k)
  have h : (2:ℝ)^s.card ≤ 1024 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs).trans (by norm_num)
  refine (last_le_cap s k).trans ?_
  rw [boxCap,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) p

theorem interval_width (hs : s.card ≤ 10) (k : ℕ → ℕ) :
    log (lastIndex s k) - log (firstIndex s k) ≤ 16 := by
  have l : (0:ℝ) < firstIndex s k := by exact_mod_cast first_pos s k
  have z : (0:ℝ) < lastIndex s k := l.trans_le (Nat.cast_le.mpr (endpoints s k))
  have u : (2:ℝ)^s.card ≤ 1024 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs).trans (by norm_num)
  have hl : volumeScale s k ≤ (firstIndex s k:ℝ) * 1024 :=
    ((div_le_iff₀ (by positivity : (0:ℝ) < 2^s.card)).mp
      (Nat.le_ceil _)).trans (mul_le_mul_of_nonneg_left u l.le)
  have big : (lastIndex s k:ℝ) ≤ firstIndex s k * 2^21 := by linarith [last_scale hs k]
  have h := log_le_log z big
  rw [log_mul l.ne' (by positivity),log_pow] at h
  push_cast at h
  linarith [log_two_lt_d9]

def sourceEval (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (z : SourcePoint) :=
  ∏ i ∈ s, (packets c f k i).eval (q:=z.1.1) (Additive.ofMul z.1.2,z.2)

lemma sourceEval_eq (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (z : SourcePoint) :
    sourceEval s k f c z =
    ∑ n ∈ Icc (firstIndex s k) (lastIndex s k), commonCoeffs s k f c n * sourcePhase n z := by
  rw [sourceEval,← box_transform (N:=lastIndex s k) _ (Nat.le_ceil _),sampleTransform,
    weightedSum_apply]
  symm
  refine sum_subset_zero_on_sdiff (Icc_subset_Icc_left (first_pos s k)) ?_ (fun n _ => rfl)
  intro n hn
  have e : boxArith s k f c n = 0 := by
    by_contra p
    have l : firstIndex s k ≤ n := Nat.ceil_le.mpr
      ((div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (box_support p).1))
    exact (mem_sdiff.mp hn).2 (mem_Icc.mpr ⟨l,(mem_Icc.mp (mem_sdiff.mp hn).1).2⟩)
  rw [e,Complex.ofReal_zero,zero_mul]

theorem sparse_box_sieve {J : ℕ} {D : ℝ} {W : Finset SourcePoint} (b : SourceBox W J D)
    (hs : s.card ≤ 10) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :
    (∑ z ∈ W, ‖sourceEval s k f c z‖^2) ≤
      sparseCost (lastIndex s k) J D W * lineMass (commonCoeffs s k f c) (lastIndex s k) := by
  simp_rw [sourceEval_eq]
  refine (sparse_sieve b (first_pos s k) (endpoints s k) (interval_width hs k) _).trans ?_
  have dp := b.d1
  have lg := log_nonneg (by linarith : 1 ≤ 2*D)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_left (first_pos s k)) (by intros; positivity))
    (by unfold sparseCost; positivity)

end

section

/-! ### ConductorWindow -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

variable {Q J : ℕ} {W : Finset SourcePoint} {D C : ℝ}

def conductorWindow (Q J : ℕ) : Finset SourcePoint :=
  ((Icc 1 Q).sigma fun q =>
    (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)) ×ˢ
    Icc (-(J:ℤ)) J

lemma conductor_mem {z : SourcePoint} :
    z ∈ conductorWindow Q J ↔
      (1 ≤ z.1.1 ∧ z.1.1 ≤ Q) ∧ z.1.2.IsPrimitive ∧ -(J:ℤ) ≤ z.2 ∧ z.2 ≤ J := by
  simp only [conductorWindow,mem_product,mem_sigma,mem_filter,mem_univ,true_and,
    mem_Icc,and_assoc]

theorem conductor_count (Q J : ℕ) : (conductorWindow Q J).card ≤ Q^2*(2*J+1) := by
  rw [conductorWindow,card_product,card_sigma,Int.card_Icc]
  have k : ((J:ℤ)+1 - -J).toNat = 2*J+1 := by omega
  rw [k]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, Q := by
      refine sum_le_sum fun q hq => ?_
      let : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
      refine (card_filter_le ..).trans ?_
      rw [card_univ,← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (Nat.totient_le q).trans (mem_Icc.mp hq).2
    _ = Q^2 := by simp [sq,Nat.card_Icc]

def sieveConst : ℝ := 8*π^3*(1+(10*log 2)^2)

lemma sieveConst_pos : 0 < sieveConst := by unfold sieveConst; positivity

theorem conductor_window_bound (hs : s.card ≤ 10) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) (Q : ℕ) (hj : 1 ≤ J) :
    (∑ z ∈ conductorWindow Q J, ‖sourceEval s k f c z‖^2) ≤
      sieveConst*((lastIndex s k:ℝ)+Q^2*(J:ℝ)) *
        lineMass (commonCoeffs s k f c) (lastIndex s k) := by
  rw [conductorWindow,sum_product,sum_sigma]
  exact common_box_sieve hs k f c Q hj (Nat.le_ceil _)

lemma SourceBox.subset (b : SourceBox W J D) : W ⊆ conductorWindow ⌊2*D⌋₊ J := by
  intro z hz
  obtain ⟨a,p,r⟩ := b.valid z hz
  have u := _root_.abs_le.mp (b.height z hz)
  exact conductor_mem.mpr ⟨⟨a,Nat.le_floor p⟩,r,by exact_mod_cast u⟩

def jointCost (N J : ℕ) (D : ℝ) (W : Finset SourcePoint) :=
  min (sieveConst*((N:ℝ)+(2*D)^2*J)) (sparseCost N J D W)

theorem two_sieves (b : SourceBox W J D)
    (p : Factors 1 s (packets c f k) (lengths k) C) {t : Finset ℕ} (sub : t ⊆ s) :
    (∑ z ∈ W, ‖sourceEval t k f c z‖^2) ≤
      jointCost (lastIndex t k) J D W * ((lastIndex t k:ℝ)*divisorLoss C (lastIndex t k)) := by
  have small := (card_le_card sub).trans p.small
  have dp := b.d1
  have lg := log_nonneg (by linarith : 1 ≤ 2*D)
  have sp := sieveConst_pos
  have bp : 0 ≤ jointCost (lastIndex t k) J D W := by unfold jointCost sparseCost; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (common_mass p sub _) bp)
  have mp : 0 ≤ lineMass (commonCoeffs t k f c) (lastIndex t k) := by unfold lineMass; positivity
  rw [jointCost,min_mul_of_nonneg _ _ mp]
  refine le_min ?_ (sparse_box_sieve b small k f c)
  refine (sum_le_sum_of_subset_of_nonneg b.subset (by intros; positivity)).trans
    ((conductor_window_bound small k f c _ b.j1).trans ?_)
  have l := Nat.floor_le (by linarith : 0 ≤ 2*D)
  gcongr

end

section

/-! ### WindowBounds -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

variable {F B A : ℝ} {J Q : ℕ}
def maxSource (X F : ℝ) := ⌊X^(1/2:ℝ)/F⌋₊
def fullWindow (X F B : ℝ) := conductorWindow (maxSource X F) (windowHeight X F B)

lemma source_height (xp : 1 < X) (lg : 1 ≤ log X) (fp : 1 ≤ F) (bp : 0 ≤ B) :
    1 ≤ windowHeight X F B ∧
      (maxSource X F:ℝ)^2 * windowHeight X F B ≤ X*(2*log X^B) := by
  have x : 0 < X := by linarith
  have y : 0 < F := by linarith
  have p : 1 ≤ log X^B := one_le_rpow lg bp
  have lp : 1 ≤ F*log X^B := one_le_mul_of_one_le_of_one_le fp p
  have u : (windowHeight X F B:ℝ) ≤ 2*(F*log X^B) :=
    (Nat.ceil_lt_add_one (zero_le_one.trans lp)).le.trans (by linarith)
  have h := Nat.floor_le (by positivity : 0 ≤ X^(1/2:ℝ)/F)
  have w : (maxSource X F:ℝ)*F ≤ X^(1/2:ℝ) := (le_div_iff₀ y).mp h
  have sqr := pow_le_pow_left₀ (by positivity) w 2
  rw [← Real.sqrt_eq_rpow,sq_sqrt x.le] at sqr
  have j : 1 ≤ (windowHeight X F B:ℝ) := lp.trans (Nat.le_ceil _)
  have m : 0 < log X := by linarith
  refine ⟨by exact_mod_cast j,?_⟩
  calc
    _ ≤ (maxSource X F:ℝ)^2*(2*(F*log X^B)) := mul_le_mul_of_nonneg_left u (sq_nonneg _)
    _ = ((maxSource X F:ℝ)^2*F)*(2*log X^B) := by ring
    _ ≤ X*(2*log X^B) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [mul_pow] at sqr
      exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : F ≤ F^2) (sq_nonneg _)) sqr

theorem window_count (xp : 1 < X) (lg : 1 ≤ log X) (fp : 1 ≤ F) (bp : 0 ≤ B) :
    ((fullWindow X F B).card:ℝ) ≤ X*(6*log X^B) := by
  obtain ⟨j,h⟩ := source_height xp lg fp bp
  have t : (1:ℝ) ≤ windowHeight X F B := by exact_mod_cast j
  refine (Nat.cast_le.mpr (conductor_count (maxSource X F) (windowHeight X F B))).trans ?_
  push_cast
  linarith [mul_le_mul_of_nonneg_left t (sq_nonneg (maxSource X F:ℝ))]

lemma active_last (hs : s.card ≤ 10) (act : Active s k X η) (x : 0 < X) :
    (lastIndex s k:ℝ) ≤ 8388608*X := by
  linarith [last_scale hs k,act.2]

def meanLoss (X : ℝ) :=
  (1+2*log X)^20 * (1+2*log X)^(2^20-1:ℕ)

lemma meanLoss_nonneg (xp : 1 < X) : 0 ≤ meanLoss X := by
  have l := log_pos xp
  unfold meanLoss
  positivity

lemma divisor_loss_le (N : ℕ) (_x : 1 < X) (np : 0 < N) (u : (N:ℝ) ≤ X^2) :
    divisorLoss (1+2*log X) N ≤ meanLoss X := by
  have p : 0 < (N:ℝ) := by positivity
  have g := log_le_log p u
  rw [log_pow,Nat.cast_ofNat] at g
  unfold divisorLoss meanLoss
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith [log_natCast_nonneg N]) (by linarith) _) (by positivity)

lemma active_common_mass (hs : s.card ≤ 10) (act : Active s k X η)
    (a : LogBudget X A) (ax : A ≤ X) (x : 8388608 ≤ X)
    (kind : ∀ i ∈ s, InputKind (muCut X) (f i)) (c : Cutoff) :
    lineMass (commonCoeffs s k f c) (lastIndex s k) ≤ 8388608*X*meanLoss X := by
  have xp : 0 < X := by linarith
  have h := active_last hs act xp
  have u := h.trans ((mul_le_mul_of_nonneg_right x xp.le).trans_eq (sq X).symm)
  have p : 0 < lastIndex s k := (first_pos _ _).trans_le (endpoints s k)
  have t := inputFactors (k:=k) 1 c a hs kind (fun _ hi => box_lengths a ax
    (act.2.trans (mul_le_mul_of_nonneg_right (by linarith [a.big]) xp.le)) hi)
  exact (common_mass t (Subset.refl _) _).trans ((mul_le_mul_of_nonneg_left
    (divisor_loss_le _ a.scale p u) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right h (meanLoss_nonneg a.scale)))

end

section

/-! ### BoxMeanSquare -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

variable {F B A : ℝ}

def sourceCoeff (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X : ℝ) (z : SourcePoint) :=
  boxCoeff (q:=z.1.1) s k f c X (Additive.ofMul z.1.2,z.2)

lemma sourceCoeff_norm (x : 0 < X) (z : SourcePoint) (s : Finset ℕ)
    (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :
    ‖sourceCoeff s k f c X z‖ = ‖sourceEval s k f c z‖/X := by
  rw [sourceCoeff,coeff_norm x,sourceEval,norm_prod]

def boxLoss (X B : ℝ) :=
  sieveConst*(8388608+2*log X^B)*8388608*meanLoss X

theorem box_mean_square (hs : s.card ≤ 10) (act : Active s k X η)
    (a : LogBudget X A) (ax : A ≤ X) (x : 8388608 ≤ X)
    (lg : 1 ≤ log X) (fp : 1 ≤ F) (bp : 0 ≤ B)
    (kind : ∀ i ∈ s, InputKind (muCut X) (f i)) (c : Cutoff) :
    (∑ z ∈ fullWindow X F B, ‖sourceCoeff s k f c X z‖^2) ≤ boxLoss X B := by
  have xp : 0 < X := by linarith
  obtain ⟨j,h⟩ := source_height a.scale lg fp bp
  have t := conductor_window_bound hs k f c (maxSource X F) j
  have m := active_common_mass hs act a ax x kind c
  have sp := sieveConst_pos
  have up := active_last hs act xp
  simp only [sourceCoeff_norm xp,div_pow,← sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  refine t.trans ?_
  have mp : 0 ≤ lineMass (commonCoeffs s k f c) (lastIndex s k) := by
    unfold lineMass; positivity
  have l : 0 < log X := by linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add up h) sp.le) m mp
    (by positivity)).trans_eq ?_
  unfold boxLoss
  ring

theorem small_coeff_mass (xp : 1 < X) (lg : 1 ≤ log X) (fp : 1 ≤ F) (bp : 0 ≤ B)
    (b : SourcePoint → ℂ) :
    (∑ z ∈ fullWindow X F B with ‖b z‖ < 1/X^2, ‖b z‖^2) ≤ (6*log X^B)/X^3 := by
  have cp := window_count xp lg fp bp
  have p : 0 < X := by linarith
  calc
    _ ≤ ∑ _z ∈ fullWindow X F B, (1/X^2)^2 := by
      refine le_trans (sum_le_sum
        (g:=fun _ => (1/X^2)^2) (fun z hz => pow_le_pow_left₀ (norm_nonneg _) (mem_filter.mp hz).2.le 2))
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right cp (sq_nonneg _)).trans_eq (by field_simp)

end

end GoldbachReview
end
