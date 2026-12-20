import G20Arithmetic
import Mathlib.Analysis.Fourier.Convolution

/-! # 21　主弧积分与行界

全线反演、主次弧分割和主弧行估计，给出逐频 Bessel 界。
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section
namespace GoldbachReview

open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

section
variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

/-! ### MainArcCenters -/

lemma mainArcDensity_continuous (X t : ℝ) (q a N : ℕ) :
    Continuous (mainArcDensity X t q a N) := by
  unfold mainArcDensity majorColumn mainArcSeq e
  fun_prop

lemma mainArcProduct_continuous (X t : ℝ) (q s a N : ℕ) :
    Continuous (fun β => mainArcProduct majorColumn X t β q s a N) := by
  by_cases h : 0 < q*s
  · simp only [mainArcProduct,dite_eq_left h]
    refine continuous_finsetSum _ fun r _ => ?_
    exact ((major_column_continuous _ _ _).comp (continuous_id'.add continuous_const)).mul
      (major_column_continuous _ _ _)
  · simp only [mainArcProduct,dite_eq_right h]
    exact continuous_const

def mainArcCenters (X T t : ℝ) (q a N : ℕ) :=
  ∑ l ∈ Icc 1 ⌊T⌋₊, ∑ b ∈ range (q*l) with b.Coprime l,
    ∫ β in -(T/X)..T/X, mainArcDensity X t q a N (β + b/(q*l:ℕ))

theorem mainArcCenters_eq (hq : 0 < q) (X T t : ℝ) (a N : ℕ) :
    mainArcCenters X T t q a N = mainArcDiscrete X T t q a N := by
  have hc (l b : ℕ) : Continuous (fun β => mainArcDensity X t q a N (β + b/(q*l:ℕ))) :=
    (mainArcDensity_continuous X t q a N).comp (continuous_id'.add continuous_const)
  have hd (s : ℕ) : Continuous (fun β => (q:ℂ)*s*majorMobius T s *
      (mainArcProduct majorColumn X t β q s a N * e (-(N:ℝ)*β))) :=
    continuous_const.mul ((mainArcProduct_continuous X t q s a N).mul (major_wave_cont (-(N:ℝ))))
  calc
    _ = ∫ β in -(T/X)..T/X, ∑ l ∈ Icc 1 ⌊T⌋₊, ∑ b ∈ range (q*l) with b.Coprime l,
        mainArcDensity X t q a N (β + b/(q*l:ℕ)) := by
      rw [intervalIntegral.integral_finsetSum (fun l _ =>
        (continuous_finsetSum _ fun b _ => hc l b).intervalIntegrable _ _)]
      exact sum_congr rfl fun l _ => (intervalIntegral.integral_finsetSum
        (fun b _ => (hc l b).intervalIntegrable _ _)).symm
    _ = _ := by
      simp_rw [mainArcCenters_point hq]
      rw [intervalIntegral.integral_finsetSum (fun s _ => (hd s).intervalIntegrable _ _)]
      exact sum_congr rfl fun s _ => intervalIntegral.integral_const_mul _ _

theorem mainArcCenters_formula (hq : 0 < q) (ha : admissible N q a) (ev : Even N)
    (X T t : ℝ) :
    mainArcCenters X T t q a N =
      majorReplacement X T t q a N + mainArcFinite N q T * mainArcIntegral X T t N := by
  rw [mainArcCenters_eq hq, mainArcDiscrete_eq hq ha ev]

/-! ### MainArcFull -/

lemma mainArcDiagonal (i N k : ℕ) (hN : N ≤ k) (F : ℕ → ℂ) (h0 : F 0 = 0) :
    (∑ j ∈ Icc 1 k, if (i:ℤ)+(j:ℕ)-N=0 then F j else 0) = F (N-i) := by
  by_cases hi : i < N
  · have hj : N-i ∈ Icc 1 k := mem_Icc.mpr (by omega)
    rw [sum_eq_single_of_mem (N-i) hj (fun j _ hj => ite_eq_right (by omega))]
    exact ite_eq_left (by omega)
  · rw [Nat.sub_eq_zero_of_le (by omega),h0]
    exact sum_eq_zero fun j hj => ite_eq_right (by have := (mem_Icc.mp hj).1; omega)

def mainArcFourierPair (N : ℕ) (t : ℝ) (i j : ℕ) (x : ℝ) : ℂ :=
  (Λ i:ℂ) * (Λ j:ℂ) * e (t*i) * e (((i:ℤ)+j-N:ℤ)*x)

lemma mainArcDensity_fourier (X t x : ℝ) (q a N : ℕ) :
    mainArcDensity X t q a N x =
    ∑ i ∈ Icc 1 ⌊2*X⌋₊ with i ≡ a [MOD q], ∑ j ∈ Icc 1 ⌊2*X⌋₊,
      mainArcFourierPair N t i j x := by
  rw [mainArcDensity,majorColumn,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold mainArcSeq mainArcFourierPair
  have h : (x+t)*i + x*j + -(N:ℝ)*x = t*i + ((i:ℤ)+j-N:ℤ)*x := by push_cast; ring
  have he := congrArg e h
  simp only [e_add] at he
  linear_combination (Λ i:ℂ) * (Λ j:ℂ) * he

theorem mainArcFull (hN : N ≤ ⌊2*X⌋₊) (q a : ℕ) (t c : ℝ) :
    (∫ x in c..(c+1), mainArcDensity X t q a N x) = fullLambda N q a t := by
  let u := Icc 1 ⌊2*X⌋₊
  have hp (i j : ℕ) : Continuous (mainArcFourierPair N t i j) := by
    unfold mainArcFourierPair e; fun_prop
  have hs (i : ℕ) : Continuous (fun x => ∑ j ∈ u, mainArcFourierPair N t i j x) :=
    continuous_finsetSum u fun j _ => hp i j
  simp_rw [mainArcDensity_fourier]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hs i).intervalIntegrable _ _),fullLambda]
  calc
    _ = ∑ i ∈ u with i ≡ a [MOD q], (Λ i:ℂ) * (Λ (N-i):ℂ) * e (t*i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hp i j).intervalIntegrable _ _)]
      simp only [mainArcFourierPair,intervalIntegral.integral_const_mul,wave_orth,mul_ite,mul_one,mul_zero]
      exact mainArcDiagonal i N _ hN (fun j => (Λ i:ℂ) * (Λ j:ℂ) * e (t*i)) (by simp)
    _ = _ := by
      symm
      refine sum_subset (filter_subset_filter _ (Icc_subset_Icc_right hN)) ?_
      intro i hi h
      have hn : N ≤ i := by
        by_contra! hlt
        exact h (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,hlt.le⟩,
          (mem_filter.mp hi).2⟩)
      simp [Nat.sub_eq_zero_of_le hn]

/-! ### MainArcFourier -/

lemma mainArcSeq_sum (hX : 0 < X) (x : ℝ) :
    (∑ j ∈ Icc 1 ⌊2*X⌋₊, mainArcSeq x j) = (X:ℂ) * primeWave X x := by
  rw [primeWave_eq,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hX.ne')]
  exact sum_congr rfl fun j _ => by rw [mainArcSeq,mul_comm x]

lemma mainArcSeq_shift (a i j q : ℕ) (x : ℝ) :
    e (-(a:ℝ)*j/q) * mainArcSeq (x+j/(q:ℝ)) i =
      e ((j:ℝ) * ((i:ℤ)-a:ℤ) / q) * mainArcSeq x i := by
  have h : -(a:ℝ)*j/q + (x+j/(q:ℝ))*i =
      (j:ℝ) * ((i:ℤ)-a:ℤ) / q + x*i := by push_cast; ring
  have he := congrArg e h
  rw [e_add,e_add] at he
  unfold mainArcSeq
  linear_combination (Λ i:ℂ) * he

lemma mainArcColumn_fourier (hq : 0 < q) (hX : 0 < X) (a : ℕ) (x t : ℝ) :
    (∑ j ∈ range q, e (-(a:ℝ)*j/q) * ((X:ℂ) * primeWave X (x + j/(q:ℝ) + t))) =
      (q:ℂ) * majorColumn (2*X) (x+t) q a := by
  simp_rw [← mainArcSeq_sum hX]
  simp only [mul_sum]
  rw [sum_comm,majorColumn,sum_filter,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hs (j : ℕ) : x + j/(q:ℝ) + t = x + t + j/(q:ℝ) := by ring
  simp_rw [hs, mainArcSeq_shift]
  rw [← sum_mul, major_integer_orthogonality hq]
  have d : (q:ℤ) ∣ (i:ℤ)-a ↔ i ≡ a [MOD q] :=
    Nat.modEq_iff_dvd.symm.trans ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  simp only [d,mainArcSeq,ite_mul,mul_ite,zero_mul,mul_zero]

/-- The inverse finite Fourier transform has exactly one factor of 1/q.
    The normalization of each primeWave costs one factor of X. -/
theorem mainArcDensity_normalized (hq : 0 < q) (hX : 0 < X) (a N : ℕ) (x t : ℝ) :
    mainArcDensity X t q a N x = (X:ℂ)^2 / q *
      ∑ j ∈ range q, e (-(a:ℝ)*j/q) * (primeWave X x *
        primeWave X (x+j/(q:ℝ)+t) * e (-(N:ℝ)*x)) := by
  have hq' : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [mainArcDensity, mainArcSeq_sum hX,div_mul_eq_mul_div,eq_div_iff hq']
  calc
    _ = ((q:ℂ) * majorColumn (2*X) (x+t) q a) *
        ((X:ℂ) * primeWave X x * e (-(N:ℝ)*x)) := by ring
    _ = _ := by
      rw [← mainArcColumn_fourier hq hX,sum_mul,mul_sum]
      exact sum_congr rfl fun j _ => by ring

/-! ### MainArcKernel -/

open LixiangAnalyticNumberTheory.AnalyticTools.Summation

theorem mainArcWave_bound (X : ℝ) {β : ℝ} (hb : β ≠ 0) :
    ‖mainArcWave X β‖ ≤ 1 / |β| := by
  have he := intervalIntegral.integral_deriv_eq_sub (a:=(0:ℝ)) (b:=2*X)
    (f:=majorWave β) (fun x _ => (hasDerivAt_e_mul β x).differentiableAt)
    ((major_wave_deriv_cont β).intervalIntegrable _ _)
  simp only [major_wave_deriv,intervalIntegral.integral_const_mul] at he
  have h := (congrArg norm he).trans_le (norm_sub_le _ _)
  simp only [majorWave,norm_mul,norm_e,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,abs_of_pos pi_pos] at h
  rw [le_div_iff₀ (abs_pos.mpr hb),mainArcWave]
  nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
    (mul_nonneg (abs_nonneg β) (norm_nonneg (∫ y in (0:ℝ)..2*X, e (β*y))))]

lemma mainArcKernel_bound (X : ℝ) (N : ℕ) {β t : ℝ} (hb : 0 < |β|) (ht : |t| ≤ |β|/2) :
    ‖mainArcKernel X t N β‖ ≤ 2 * (|β|:ℝ)^(-(2:ℝ)) := by
  have hu : |β|/2 ≤ |β+t| := by
    have h := abs_add_le (β+t) (-t)
    rw [add_neg_cancel_right,abs_neg] at h
    linarith
  have hv : 0 < |β+t| := by linarith
  rw [mainArcKernel,norm_mul,norm_e,mul_one,norm_mul,Real.rpow_neg hb.le, Real.rpow_two]
  refine (mul_le_mul (mainArcWave_bound X (abs_pos.mp hv))
    (mainArcWave_bound X (abs_pos.mp hb)) (norm_nonneg _) (by positivity)).trans ?_
  field_simp
  linarith

lemma mainArcKernel_side (X : ℝ) (N : ℕ) {R t : ℝ} (hR : 0 < R) (ht : |t| ≤ R/2)
    (g : ℝ → ℝ) (hc : Continuous g) (hg : ∀ x, |g x| = |x|) :
    IntegrableOn (fun x => mainArcKernel X t N (g x)) (Set.Ioi R) ∧
    ‖∫ x in Set.Ioi R, mainArcKernel X t N (g x)‖ ≤ 2 / R := by
  have he : (-(2:ℝ)) < -1 := by norm_num
  have hs : Integrable (fun x => 2 * x^(-(2:ℝ))) (volume.restrict (Set.Ioi R)) :=
    (integrableOn_Ioi_rpow_of_lt he hR).const_mul 2
  have hb : ∀ᵐ x ∂volume.restrict (Set.Ioi R), ‖mainArcKernel X t N (g x)‖ ≤ 2*x^(-(2:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hu : R < x := hx
    have e : |g x| = x := (hg x).trans (abs_of_pos (hR.trans hu))
    exact (mainArcKernel_bound X N (β:=g x) (by linarith) (by linarith : |t| ≤ |g x|/2)).trans_eq
      (by rw [e])
  refine ⟨hs.mono' ((mainArcKernel_continuous X t N).comp hc).aestronglyMeasurable hb,?_⟩
  refine (norm_integral_le_of_norm_le hs hb).trans_eq ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt he hR,
    show -(2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one]
  ring

end

section
variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

/-! ### MainArcTails -/

def mainArcLine (X t : ℝ) (N : ℕ) : ℂ :=
  ∫ β : ℝ, mainArcKernel X t N β

theorem mainArcIntegral_tail (hX : 0 < X) (hp : 0 < T) (ht : |t| ≤ T/(2*X)) (N : ℕ) :
    Integrable (mainArcKernel X t N) ∧
    ‖mainArcIntegral X T t N - mainArcLine X t N‖ ≤ 4 * X / T := by
  let R := T/X
  have hR : 0 < R := by unfold R; positivity
  have hu : |t| ≤ R/2 := ht.trans_eq (by unfold R; ring)
  obtain ⟨hr,br⟩ := mainArcKernel_side X N hR hu id continuous_id (fun _ => rfl)
  obtain ⟨hl,bl⟩ := mainArcKernel_side X N hR hu (fun x => -x)
    continuous_id'.neg (fun x => abs_neg x)
  have h₁ : IntegrableOn (mainArcKernel X t N) (Set.Iic (-R)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,Set.neg_preimage,Set.neg_Iic,neg_neg]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hl
  have h₂ : IntegrableOn (mainArcKernel X t N) (Set.Iic R) := by
    refine IntegrableOn.mono_set (h₁.union ?_) Set.Iic_subset_Iic_union_Ioc
    exact ((mainArcKernel_continuous X t N).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h₃ : IntegrableOn (mainArcKernel X t N) (Set.Ioi R) := hr
  constructor
  · rw [← integrableOn_univ,← Set.Iic_union_Ioi (a:=R)]
    exact h₂.union h₃
  · rw [integral_comp_neg_Ioi R (mainArcKernel X t N)] at bl
    rw [norm_sub_rev,mainArcLine,mainArcIntegral,← intervalIntegral.integral_Iic_add_Ioi h₂ h₃,
      ← intervalIntegral.integral_Iic_sub_Iic h₁ h₂]
    rw [show ∀ a b c : ℂ, a+b-(a-c) = c+b from fun _ _ _ => by ring]
    refine (norm_add_le _ _).trans ((add_le_add bl br).trans_eq ?_)
    unfold R
    field_simp
    ring

theorem mainArcFinite_bound (hN : 0 < N) (q : ℕ) (T : ℝ) :
    ‖mainArcFinite N q T‖ ≤ (q:ℝ)/(q.totient:ℝ)^2 * mainArcH N := by
  rw [mainArcFinite_eq,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ ((mainArcRankin_sum hN).sum_le_tsum (Icc 1 ⌊T⌋₊)
    (fun l _ => mainArcRankin_nonneg N l))
  exact norm_sum_le_of_le _ fun l hl => (mainArcCoeff_norm N q l).trans
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr
      (by exact_mod_cast (mem_Icc.mp hl).1)))

/-! ### MainArcRecovery -/

def mainArcSegment (N : ℕ) (t : ℝ) : ℂ :=
  ∫ y in (0:ℝ)..N, e (t*y)

lemma mainArcSegment_bound (N : ℕ) (t : ℝ) :
    ‖mainArcSegment N t‖ ≤ N := by
  have h (y : ℝ) (_ : y ∈ Set.uIoc (0:ℝ) N) : ‖e (t*y)‖ ≤ 1 := (norm_e _).le
  simpa [mainArcSegment] using intervalIntegral.norm_integral_le_of_norm_le_const h

def mainArcScale (N q : ℕ) : ℝ := (q:ℝ)/(q.totient:ℝ)^2 * mainArcH N

lemma mainArcScale_nonneg (N q : ℕ) : 0 ≤ mainArcScale N q :=
  mul_nonneg (by positivity) (mainArcH_nonneg _)

theorem mainArcCenter_recovery (hq : 0 < q) (ha : admissible N q a) (ev : Even N)
    (hN : 0 < N) (hX : 1 ≤ X) (ht : 1 ≤ T) (hu : |t| ≤ T/(2*X))
    (hx : (q:ℝ) ≤ 2*X) (hn : (N:ℝ) ≤ 2*X) :
    ‖mainArcCenters X T t q a N - fullPrediction N q t‖ ≤
      majorReplacementBound X T q + mainArcScale N q *
        (6 * X / √T + ‖mainArcLine X t N - mainArcSegment N t‖) := by
  have hp : 0 < T := by linarith
  have xp : 0 < X := by linarith
  have ht' : √T ≤ T := (Real.sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩)
  have h₁ : ‖mainArcIntegral X T t N - mainArcSegment N t‖ ≤
      4 * X / √T + ‖mainArcLine X t N - mainArcSegment N t‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mainArcLine X t N) _).trans
      (add_le_add ?_ le_rfl)
    exact (mainArcIntegral_tail xp hp hu N).2.trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) ht')
  let D := ((singular N / admissibleCount N q:ℝ):ℂ)
  have h₂ : ‖mainArcFinite N q T - D‖ ≤ mainArcScale N q / √T :=
    (mainArcFinite_tail hN hq ev hp).trans_eq (by unfold mainArcScale; ring)
  have e : mainArcCenters X T t q a N - fullPrediction N q t =
      majorReplacement X T t q a N +
      (mainArcFinite N q T * (mainArcIntegral X T t N - mainArcSegment N t) +
        (mainArcFinite N q T - D) * mainArcSegment N t) := by
    rw [mainArcCenters_formula hq ha ev,fullPrediction]
    unfold D mainArcSegment
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add
    (major_replacement_point hX hp.le hu hq hx ha.2.1 N) ?_)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add
    (mul_le_mul (mainArcFinite_bound hN q T) h₁ (norm_nonneg _) (mainArcScale_nonneg N q))
    (mul_le_mul h₂ ((mainArcSegment_bound N t).trans hn) (norm_nonneg _)
      (div_nonneg (mainArcScale_nonneg N q) (Real.sqrt_nonneg _)))).trans_eq ?_
  unfold mainArcScale
  ring

/-! ### MainArcBox -/

open scoped FourierTransform Convolution

def mainArcBox (X t : ℝ) : ℝ → ℂ :=
  (Set.Icc 0 (2*X)).indicator (fun y => e (t*y))

lemma mainArcBox_integrable (X t : ℝ) : Integrable (mainArcBox X t) := by
  rw [mainArcBox,integrable_indicator_iff measurableSet_Icc]
  exact (major_wave_cont t).integrableOn_Icc

def mainArcConvolution (X t : ℝ) : ℝ → ℂ :=
  mainArcBox X t ⋆[ContinuousLinearMap.mul ℂ ℂ] mainArcBox X 0

lemma mainArcConvolution_integrable (X t : ℝ) : Integrable (mainArcConvolution X t) :=
  (mainArcBox_integrable X t).integrable_convolution _ (mainArcBox_integrable X 0)

lemma mainArcConvolution_val (X t x : ℝ) :
    mainArcConvolution X t x =
      ∫ y in Set.Icc (max 0 (x-2*X)) (min x (2*X)), e (t*y) := by
  rw [mainArcConvolution,convolution_def,← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.mul_apply',mainArcBox,Set.indicator,Set.mem_Icc,max_le_iff,le_min_iff,zero_mul]
  have hue : e 0 = 1 := by simp [e]
  rw [hue]
  have h : ((0 ≤ y ∧ x-2*X ≤ y) ∧ y ≤ x ∧ y ≤ 2*X) ↔
      ((0 ≤ y ∧ y ≤ 2*X) ∧ 0 ≤ x-y ∧ x-y ≤ 2*X) := by
    constructor <;> rintro ⟨⟨_,_⟩,_,_⟩ <;> constructor <;> constructor <;> linarith
  simp only [h]
  split_ifs <;> first | solve | simp | tauto

lemma mainArcInterval_empty (a b : ℝ) (f : ℝ → ℂ) :
    (∫ y in Set.Icc a b, f y) = ∫ y in a..max a b, f y := by
  by_cases h : a ≤ b
  · rw [max_eq_right h,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le h]
  · rw [max_eq_left (le_of_not_ge h),Set.Icc_eq_empty h]
    simp

theorem mainArcConvolution_continuous (X t : ℝ) : Continuous (mainArcConvolution X t) := by
  let l := fun x => max 0 (x-2*X)
  let u := fun x => max (l x) (min x (2*X))
  have hl : Continuous l := by unfold l; fun_prop
  have hu : Continuous u := by unfold u; fun_prop
  have hi (a b : ℝ) : IntervalIntegrable (fun y => e (t*y)) volume a b :=
    (major_wave_cont t).intervalIntegrable a b
  have hp := intervalIntegral.continuous_primitive hi 0
  convert (hp.comp hu).sub (hp.comp hl) using 1
  funext x
  rw [mainArcConvolution_val, mainArcInterval_empty]
  exact (intervalIntegral.integral_interval_sub_left (hi 0 (u x)) (hi 0 (l x))).symm

theorem mainArcConvolution_segment (hN : (N:ℝ) ≤ 2*X) (t : ℝ) :
    mainArcConvolution X t N = mainArcSegment N t := by
  rw [mainArcConvolution_val, max_eq_left (sub_nonpos.mpr hN),min_eq_left hN,mainArcSegment,
    intervalIntegral.integral_of_le (Nat.cast_nonneg N),integral_Icc_eq_integral_Ioc]

end

section
variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

/-! ### MainArcInversion -/

open scoped FourierTransform Convolution

lemma mainArcFourier_eq (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = ∫ y, e (-w*y) * f y := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul,e]
  congr 2
  push_cast
  ring

lemma mainArcBox_fourier (hX : 0 < X) (t w : ℝ) :
    𝓕 (mainArcBox X t) w = mainArcWave X (-w+t) := by
  rw [mainArcFourier_eq,mainArcWave,intervalIntegral.integral_of_le (by positivity),
    ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [mainArcBox, Set.indicator,add_mul,e_add]
  split <;> simp

lemma mainArcConvolution_fourier (hX : 0 < X) (t w : ℝ) :
    𝓕 (mainArcConvolution X t) w = mainArcWave X (-w+t) * mainArcWave X (-w) := by
  rw [mainArcConvolution, Real.fourier_mul_convolution_eq (mainArcBox_integrable X t)
    (mainArcBox_integrable X 0),mainArcBox_fourier hX,mainArcBox_fourier hX,add_zero]

lemma mainArcKernel_integrable (hX : 0 < X) (t : ℝ) (N : ℕ) :
    Integrable (mainArcKernel X t N) := by
  have h : |t| ≤ ((1+|t|)*(2*X))/(2*X) := by
    rw [mul_div_cancel_right₀ _ (by positivity)]
    linarith
  exact (mainArcIntegral_tail hX (by positivity) h N).1

lemma mainArcConvolution_fourier_integrable (hX : 0 < X) (t : ℝ) :
    Integrable (𝓕 (mainArcConvolution X t)) := by
  have he : e 0 = 1 := by simp [e]
  have eq : 𝓕 (mainArcConvolution X t) = fun w => mainArcKernel X t 0 (-w) := by
    funext w
    rw [mainArcConvolution_fourier hX,mainArcKernel]
    simp [he]
  rw [eq]
  exact (mainArcKernel_integrable hX t 0).comp_neg

/-- Invert the convolution of a modulated box and a constant box at the
    actual row N. There is no sign change left on the modulation. -/
theorem mainArcLine_eq (hX : 0 < X) (hN : (N:ℝ) ≤ 2*X) (t : ℝ) :
    mainArcLine X t N = mainArcSegment N t := by
  rw [← mainArcConvolution_segment hN,
    ← (mainArcConvolution_integrable X t).fourierInv_fourier_eq
      (mainArcConvolution_fourier_integrable hX t)
      (mainArcConvolution_continuous X t).continuousAt,
    Real.fourierInv_eq_fourier_neg,mainArcFourier_eq,mainArcLine,
    ← integral_neg_eq_self (mainArcKernel X t N) volume]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [mainArcKernel,mainArcConvolution_fourier hX,neg_neg,neg_mul_neg]
  ring

end

section
variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

/-! ### MainArcCost -/

open LixiangAnalyticNumberTheory.AdditiveNumberTheory

def mainArcErrors (T t X : ℝ) (N q : ℕ) (d : ℝ) : Prop :=
  ∀ a, admissible N q a → ‖mainArcCenters X T t q a N - fullPrediction N q t‖ ≤ d

def mainArcCost (X T : ℝ) (N q : ℕ) :=
  majorReplacementBound X T q + mainArcScale N q * (6*X/√T)

lemma mainArcCost_bound (hX : 1 < X) (ht : 1 ≤ T) (hu : |t| ≤ T/(2*X))
    (hn : N ∈ rows X) (hq : 0 < q) (hx : (q:ℝ) ≤ 2*X) :
    mainArcErrors T t X N q (mainArcCost X T N q) := by
  have hp : 0 < N := Nat.zero_le _ |>.trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
  have ev : Even N := (mem_filter.mp hn).2
  have hl := mainArcLine_eq (by linarith : 0 < X) (row_upper hX hn) t
  intro a ha
  simpa only [mainArcCost,hl,sub_self,norm_zero,add_zero] using
    mainArcCenter_recovery hq ha ev hp hX.le ht hu hx (row_upper hX hn)

def mainArcExponent (b : ℝ) : ℕ := 2 + 2^⌈b⌉₊

def mainArcLoss (b : ℝ) : ℝ := 36 * 2^(mainArcExponent b)

lemma mainArcLoss_pos (b : ℝ) : 0 < mainArcLoss b := by
  unfold mainArcLoss; positivity

lemma mainArcModulus_limit (x1 : 1 ≤ X) (th : θ < 1/2) (hq : q ∈ moduli X θ) :
    (q:ℝ) ≤ X := by
  have xp : 0 < X := by linarith
  exact (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans ((Nat.floor_le (by positivity)).trans
    (rpow_le_self_of_one_le x1 (by linarith)))

lemma mainArcModulus_point (x1 : 1 ≤ X) (th : θ < 1/2) (hq : q ∈ moduli X θ) (b : ℝ) :
    tau q^b * ((q:ℝ)/(q.totient:ℝ)^2) ≤
      (6*(1+log X))^2 * (tau q^⌈b⌉₊/q) := by
  have qp : 0 < q := (mem_Icc.mp hq).1
  have qp' : 0 < (q:ℝ) := by positivity
  have qt : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr qp
  have h := (div_totient_le_six_mul_log qp).trans
    (show 6*(1+log q) ≤ 6*(1+log X) by linarith [log_le_log qp' (mainArcModulus_limit x1 th hq)])
  have u : tau q^b ≤ tau q^⌈b⌉₊ := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (tau_ge_one_major qp) (Nat.le_ceil b)
  have tp := zero_le_one.trans (tau_ge_one_major qp)
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) h 2)
    (div_le_div_of_nonneg_right u qp'.le) (by positivity) (sq_nonneg _))
  apply le_of_eq
  field_simp

theorem mainArcModulus_sum (x1 : 1 ≤ X) (lg : 1 ≤ log X) (th : θ < 1/2) (b : ℝ) :
    (∑ q ∈ moduli X θ, tau q^b * ((q:ℝ)/(q.totient:ℝ)^2)) ≤
      mainArcLoss b * log X^(mainArcExponent b) := by
  have xp : 0 < X := by linarith
  have le : (⌊X^θ⌋₊:ℝ) ≤ X^θ := Nat.floor_le (by positivity)
  have n := le.trans (rpow_le_self_of_one_le x1 (by linarith))
  refine (sum_le_sum fun q hq => mainArcModulus_point x1 th hq b).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (major_harmonic x1 _ n ⌈b⌉₊) (sq_nonneg _)).trans ?_
  calc
    _ = 36 * (1+log X)^(mainArcExponent b) := by
      rw [mainArcExponent,pow_add]; ring
    _ ≤ 36 * (2*log X)^(mainArcExponent b) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by norm_num)
    _ = _ := by rw [mainArcLoss,mul_pow,mul_assoc]

end

section
variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

/-! ### MainArcRowWeight -/

open LixiangAnalyticNumberTheory.AdditiveNumberTheory

def mainArcRowWeight (b : ℝ) (N : ℕ) := 1 + 6 * mainArcLoss b * mainArcH N

def mainArcRowConstant (b : ℝ) :=
  √(4 + 4 * (6*mainArcLoss b)^2 * mainArcConstant 4^2 * mainArcConstant 8)

lemma mainArcRowConstant_pos (b : ℝ) : 0 < mainArcRowConstant b := by
  have := mainArcConstant_pos 8
  unfold mainArcRowConstant
  positivity

theorem mainArcRowWeight_moment (xp : 0 < X) (b : ℝ) :
    (∑ n ∈ rows X, mainArcRowWeight b n ^ 2) ≤ X * mainArcRowConstant b ^ 2 := by
  let k := ⌊2*X⌋₊
  have he : rows X ⊆ Icc 1 k := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨by omega,h2⟩
  have hp (n : ℕ) :
      mainArcRowWeight b n ^ 2 ≤ 2 + 2 * (6 * mainArcLoss b)^2 * mainArcH n ^ 2 := by
    rw [mainArcRowWeight]
    nlinarith [sq_nonneg (1 - 6*mainArcLoss b * mainArcH n)]
  have hu : (k:ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
  have h8 := mainArcConstant_pos 8
  refine (sum_le_sum_of_subset_of_nonneg he (fun n _ _ => sq_nonneg (mainArcRowWeight b n))).trans
    ((sum_le_sum fun n _ => hp n).trans ?_)
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ((mainArcH_second_moment k).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu h8.le) (sq_nonneg _)))
        (by positivity : (0:ℝ) ≤ 2 * (6*mainArcLoss b)^2))).trans_eq ?_
  rw [mainArcRowConstant,Real.sq_sqrt (by positivity)]
  ring

lemma mainArcSaving (xp : 0 < X) (lg : 1 ≤ log X)
    (power : (mainArcExponent b:ℝ) + (A+2) ≤ P/2) (N : ℕ) :
    (mainArcLoss b * log X^(mainArcExponent b)) * (mainArcH N * (6*X/√(log X^P))) ≤
    (6 * mainArcLoss b * mainArcH N) * (X/log X^(A+2)) := by
  have lp : 0 < log X := by linarith
  have l := mainArcLoss_pos b
  have h := mainArcH_nonneg N
  have hu : log X^(mainArcExponent b) * log X^(A+2) ≤ √(log X^P) := by
    rw [← rpow_natCast,← rpow_add lp,Real.sqrt_eq_rpow,← Real.rpow_mul lp.le]
    exact rpow_le_rpow_of_exponent_le lg (power.trans_eq (by ring))
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hu) h)
    (by positivity : 0 ≤ mainArcLoss b * log X^(mainArcExponent b))) ?_
  apply le_of_eq
  field_simp

end

section
variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

/-! ### MainArcRows -/

open LixiangAnalyticNumberTheory.AdditiveNumberTheory

lemma mainArcRowError (x1 : 1 ≤ X) (lg : 1 ≤ log X) (th : θ < 1/2)
    (power : (mainArcExponent b:ℝ) + (A+2) ≤ P/2)
    (budget : (∑ q ∈ moduli X θ, tau q^b * majorReplacementBound X (log X^P) q) ≤
       X/log X^(A+2)) (N : ℕ) :
    rowError X θ b (mainArcCost X (log X^P)) N ≤ mainArcRowWeight b N * (X/log X^(A+2)) := by
  have xp : 0 < X := by linarith
  have h := mainArcH_nonneg N
  calc
    _ = (∑ q ∈ moduli X θ, tau q^b * majorReplacementBound X (log X^P) q) +
        (∑ q ∈ moduli X θ, tau q^b * ((q:ℝ)/(q.totient:ℝ)^2)) *
          (mainArcH N * (6*X/√(log X^P))) := by
      rw [rowError,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun q _ => by unfold mainArcCost mainArcScale tau; ring
    _ ≤ _ := by
      rw [mainArcRowWeight,add_mul,one_mul]
      exact add_le_add budget ((mul_le_mul_of_nonneg_right (mainArcModulus_sum x1 lg th b)
        (by positivity)).trans (mainArcSaving xp lg power N))

/-- The full weighted row estimate for the sum of the major center integrals.
    It holds before selecting a residue class in any individual row. -/
theorem mainArcRows (tp : 0 ≤ θ) (th : θ < 1/2) (bp : 0 ≤ b) (ap : 0 ≤ A)
    (power : (mainArcExponent b:ℝ) + (A+2) ≤ P/2) :
    ∀ᶠ X : ℝ in atTop, let T := log X^P; ∀ t : ℝ, |t| ≤ T/(2*X) →
      rowEstimate (mainArcErrors T t) X θ b (mainArcRowConstant b * X/log X^(A+2)) := by
  have pp : 0 ≤ P := by linarith [Nat.cast_nonneg (α:=ℝ) (mainArcExponent b)]
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    major_replacement tp th pp bp (by positivity : 0 ≤ A+2)] with X x1 lg major
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have ht : 1 ≤ log X^P := Real.one_le_rpow lg pp
  have hc (N : ℕ) (q : ℕ) (hq : q ∈ moduli X θ) : 0 ≤ mainArcCost X (log X^P) N q :=
    add_nonneg (major.1 q hq).1 (mul_nonneg (mainArcScale_nonneg _ _) (by positivity))
  intro T t hu
  refine ⟨mainArcCost X T, fun N hn q hq => ⟨hc N q hq,mainArcCost_bound x1 ht hu hn
    (mem_Icc.mp hq).1 ((mainArcModulus_limit x1.le th hq).trans (by linarith))⟩,?_⟩
  have hp (N : ℕ) : 0 ≤ rowError X θ b (mainArcCost X T) N :=
    sum_nonneg fun q hq => mul_nonneg (by positivity) (hc N q hq)
  refine (sum_le_sum fun n _ => pow_le_pow_left₀ (hp n)
    (mainArcRowError x1.le lg th power major.2 n) 2).trans ?_
  simp only [mul_pow,← sum_mul]
  refine (mul_le_mul_of_nonneg_right (mainArcRowWeight_moment xp b)
    (sq_nonneg (X/log X^(A+2)))).trans_eq ?_
  ring

end

section
variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

variable {R x : ℝ} {l k c d : ℕ}

/-! ### MainArcSpacing -/

abbrev MainArcIndex := Σ _ : ℕ, ℕ

def mainArcList (q : ℕ) (T : ℝ) : Finset MainArcIndex :=
  (Icc 1 ⌊T⌋₊).sigma (fun l => (range (q*l)).filter fun c => c.Coprime l)

def mainArcPatch (q : ℕ) (R : ℝ) (i : MainArcIndex) :=
  Set.Icc (-R + i.2/(q*i.1:ℕ)) (R + i.2/(q*i.1:ℕ))

lemma mainArcList_mem (ht : 1 ≤ T) :
    (⟨l,c⟩ : MainArcIndex) ∈ mainArcList q T ↔
      (1 ≤ l ∧ (l:ℝ) ≤ T) ∧ c < q*l ∧ c.Coprime l := by
  simp only [mainArcList,mem_sigma,mem_filter,mem_range,mem_Icc,
    Nat.le_floor_iff (by linarith : 0 ≤ T)]

lemma mainArcSpacing (hr : 0 ≤ R) (ht : 1 ≤ T)
    (hu : 2*R*q*T*T < 1) (hl : (l:ℝ) ≤ T) (hk : (k:ℝ) ≤ T) :
    2*R*q*l*k < 1 :=
  lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity))
    hk (by positivity) (by have : 0 ≤ T := zero_le_one.trans ht; positivity)) hu

lemma mainArcPatch_unique (hq : 0 < q) (hr : 0 ≤ R) (ht : 1 ≤ T)
    (hu : 2*R*q*T*T < 1) (hl : (⟨l,c⟩ : MainArcIndex) ∈ mainArcList q T)
    (hk : (⟨k,d⟩ : MainArcIndex) ∈ mainArcList q T)
    (hx : x ∈ mainArcPatch q R ⟨l,c⟩) (hy : x ∈ mainArcPatch q R ⟨k,d⟩) :
    (⟨l,c⟩ : MainArcIndex) = ⟨k,d⟩ := by
  obtain ⟨⟨lp,lt'⟩,_,lc⟩ := (mainArcList_mem ht).mp hl
  obtain ⟨⟨kp,kt⟩,_,kd⟩ := (mainArcList_mem ht).mp hk
  have hsmall := mainArcSpacing hr ht hu lt' kt
  have hp : 0 < (q:ℝ)*l*k := by positivity
  have he : (c:ℝ)*k - d*l =
      (c/(q*l:ℕ) - d/(q*k:ℕ)) * ((q:ℝ)*l*k) := by
    push_cast
    field_simp
  simp only [mainArcPatch,Set.mem_Icc] at hx hy
  have ha : |(c:ℝ)*k - d*l| < 1 := by
    rw [he,abs_mul,abs_of_pos hp]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (_root_.abs_le.mpr (show -(2*R) ≤ c/(q*l:ℕ) - d/(q*k:ℕ) ∧
        c/(q*l:ℕ) - d/(q*k:ℕ) ≤ 2*R by constructor <;> linarith)) hp.le) ?_
    convert hsmall using 1
    ring
  obtain ⟨u,v⟩ := _root_.abs_lt.mp ha
  have e : c*k = d*l := by
    have h1 : c*k < d*l + 1 := by exact_mod_cast (show (c:ℝ)*k < d*l + 1 by linarith)
    have h2 : d*l < c*k + 1 := by exact_mod_cast (show (d:ℝ)*l < c*k + 1 by linarith)
    omega
  have h1 := lc.symm.dvd_of_dvd_mul_left (e.symm ▸ Nat.dvd_mul_left l d : l ∣ c*k)
  have h2 := kd.symm.dvd_of_dvd_mul_left (e ▸ Nat.dvd_mul_left k c : k ∣ d*l)
  have eql := Nat.dvd_antisymm h1 h2
  subst k
  rw [Nat.eq_of_mul_eq_mul_right lp e]

lemma mainArcPatch_subset (hq : 0 < q) (hr : 0 ≤ R) (ht : 1 ≤ T)
    (hu : 2*R*q*T*T < 1) {i : MainArcIndex} (hi : i ∈ mainArcList q T) :
    mainArcPatch q R i ⊆ Set.Ico (-R) (-R+1) := by
  obtain ⟨l,c⟩ := i
  obtain ⟨⟨lp,lt'⟩,cl,_⟩ := (mainArcList_mem ht).mp hi
  have h := mainArcSpacing hr ht hu lt' (k:=1) (by simpa)
  norm_num at h
  have h1 : (c:ℝ)+1 ≤ (q*l:ℕ) := by exact_mod_cast cl
  have h2 : (c:ℝ)/(q*l:ℕ) < 1 - 2*R := by
    rw [div_lt_iff₀ (by positivity : 0 < ((q*l:ℕ):ℝ))]
    push_cast at h1 ⊢
    linarith
  intro x hx
  simp only [mainArcPatch,Set.mem_Icc] at hx
  exact ⟨by linarith [show 0 ≤ (c:ℝ)/(q*l:ℕ) by positivity],by linarith⟩

/-! ### MainArcCover -/

def mainArcUnion (q : ℕ) (T R : ℝ) : Set ℝ :=
  ⋃ i ∈ mainArcList q T, mainArcPatch q R i

lemma mainArcReduce (hq : 0 < q) (ht : 1 ≤ T) (lp : 1 ≤ l) (lt' : (l:ℝ) ≤ T)
    (cl : c < q*l) (hx : |x - (c:ℝ)/(q*l:ℕ)| ≤ R) :
    x ∈ mainArcUnion q T R := by
  let g := c.gcd l
  have gp : 0 < g := Nat.gcd_pos_of_pos_right c lp
  have h₁ : c/g*g = c := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h₂ : l/g*g = l := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hp : 1 ≤ l/g := Nat.div_pos (Nat.le_of_dvd lp (Nat.gcd_dvd_right c l)) gp
  have he : (c:ℝ)/(q*l:ℕ) = ((c/g:ℕ):ℝ)/(q*(l/g):ℕ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (show c * (q*(l/g)) = c/g * (q*l) by
      calc
        _ = (c/g*g) * (q*(l/g)) := congrArg (· * (q*(l/g))) h₁.symm
        _ = c/g * (q*(l/g*g)) := by ring
        _ = _ := by rw [h₂])
  rw [he] at hx
  refine Set.mem_iUnion₂.mpr ⟨⟨l/g,c/g⟩,(mainArcList_mem ht).mpr
    ⟨⟨hp,(Nat.cast_le.mpr (Nat.div_le_self _ _)).trans lt'⟩,?_,
      Nat.coprime_div_gcd_div_gcd gp⟩,?_⟩
  · rw [Nat.div_lt_iff_lt_mul gp,mul_assoc,h₂]
    exact cl
  · simp only [mainArcPatch,Set.mem_Icc]
    obtain ⟨u,v⟩ := _root_.abs_le.mp hx
    constructor <;> linarith

lemma mainArcCover (hq : 0 < q) (hr : 0 ≤ R) (ht : 1 ≤ T)
    (hu : 2*R*q*T*T < 1) (hx : x ∈ Set.Ico (-R) (-R+1))
    (hn : x ∉ minorAway q T R) : x ∈ mainArcUnion q T R := by
  change ¬ ∀ l : ℕ, 1 ≤ l → (l:ℝ) ≤ T → ∀ h : ℤ, R < |x - (h:ℝ)/(q*l)| at hn
  push Not at hn
  obtain ⟨l,lp,lt',h,v⟩ := hn
  have hq' : 0 < (q:ℝ)*l := by positivity
  obtain ⟨ha,hb⟩ := _root_.abs_le.mp v
  obtain ⟨lo,up⟩ := hx
  have h1 : -1 < (h:ℝ) := by
    have h2 := mainArcSpacing hr ht hu lt' (k:=1) (by simpa)
    norm_num at h2
    have h3 := (le_div_iff₀ hq').mp (show -(2*R) ≤ (h:ℝ)/(q*l) by linarith)
    linarith
  have h2 : (h:ℝ) < (q*l:ℕ) := by
    push_cast
    have h3 := (div_lt_iff₀ hq').mp (show (h:ℝ)/(q*l) < 1 by linarith)
    linarith
  have h3 : (-1:ℤ) < h := by exact_mod_cast h1
  have h4 : h < (q*l:ℕ) := by exact_mod_cast h2
  have h5 : (h.toNat:ℝ) = h := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ h by omega)
  refine mainArcReduce hq ht lp lt' (c:=h.toNat) (by omega) ?_
  rw [h5,Nat.cast_mul]
  exact v

lemma mainArcUnion_iff (hq : 0 < q) (hr : 0 ≤ R) (ht : 1 ≤ T)
    (hu : 2*R*q*T*T < 1) :
    x ∈ mainArcUnion q T R ↔ x ∈ Set.Ico (-R) (-R+1) ∧ x ∉ minorAway q T R := by
  refine ⟨fun h => ?_,fun h => mainArcCover hq hr ht hu h.1 h.2⟩
  obtain ⟨⟨l,c⟩,hl,hx⟩ := Set.mem_iUnion₂.mp h
  refine ⟨mainArcPatch_subset hq hr ht hu hl hx,fun hm => ?_⟩
  obtain ⟨lp,lt'⟩ := ((mainArcList_mem ht).mp hl).1
  have s := hm l lp lt' c
  simp only [mainArcPatch,Set.mem_Icc,Nat.cast_mul] at hx
  rw [Int.cast_natCast] at s
  exact (not_le.mpr s) (_root_.abs_le.mpr (by constructor <;> linarith))

/-! ### MainArcPartition -/

lemma mainArcUnion_integral (hq : 0 < q) (hr : 0 ≤ T/X) (ht : 1 ≤ T)
    (hu : 2*(T/X)*q*T*T < 1) (t : ℝ) (a N : ℕ) :
    (∫ x in mainArcUnion q T (T/X), mainArcDensity X t q a N x) =
      mainArcCenters X T t q a N := by
  have hd : (↑(mainArcList q T) : Set MainArcIndex).PairwiseDisjoint
      (mainArcPatch q (T/X)) := by
    rintro ⟨l,c⟩ hl ⟨k,d⟩ hk hne
    exact Set.disjoint_left.mpr fun _ hx hy =>
      hne (mainArcPatch_unique hq hr ht hu hl hk hx hy)
  rw [mainArcUnion,integral_biUnion_finset (s:=mainArcPatch q (T/X)) (mainArcList q T) (fun _ _ => measurableSet_Icc)
    hd (fun _ _ => (mainArcDensity_continuous X t q a N).integrableOn_Icc)]
  rw [mainArcList,sum_sigma,mainArcCenters]
  refine sum_congr rfl fun l _ => sum_congr rfl fun c _ => ?_
  rw [intervalIntegral.integral_comp_add_right,mainArcPatch,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith)]

lemma mainArcDensity_periodic (X t : ℝ) (q a N : ℕ) :
    Function.Periodic (mainArcDensity X t q a N) 1 := by
  intro x
  simp only [mainArcDensity_fourier,mainArcFourierPair,mul_add,mul_one,e_add_int]

lemma mainArcMinor_periodic (hq : 0 < q) (X T t : ℝ) (a N : ℕ) :
    Function.Periodic ((minorSet X T q).indicator (mainArcDensity X t q a N)) 1 := by
  intro x
  have hu := minor_add_iff (T:=T) (r:=T/X) (x:=x) hq (q:ℤ)
  rw [Int.cast_natCast,div_self (by positivity : (q:ℝ) ≠ 0)] at hu
  by_cases h : x ∈ minorSet X T q
  · have h' : x+1 ∈ minorSet X T q := hu.mpr h
    rw [Set.indicator_of_mem h',Set.indicator_of_mem h,mainArcDensity_periodic X t q a N x]
  · have h' : x+1 ∉ minorSet X T q := mt hu.mp h
    rw [Set.indicator_of_notMem h',Set.indicator_of_notMem h]

def mainArcMinor (X T t : ℝ) (q a N : ℕ) : ℂ :=
  ∫ x in Set.Ioc (0:ℝ) 1 ∩ minorSet X T q, mainArcDensity X t q a N x

lemma mainArcMinor_shift (hq : 0 < q) (X T t r : ℝ) (a N : ℕ) :
    (∫ x in Set.Ico r (r+1) ∩ minorSet X T q, mainArcDensity X t q a N x) =
    mainArcMinor X T t q a N := by
  have h := (mainArcMinor_periodic hq X T t a N).intervalIntegral_add_eq r 0
  rw [zero_add,intervalIntegral.integral_of_le (by linarith : r ≤ r+1),
    intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,minorSet,
    setIntegral_indicator (minor_measurable q T (T/X)),
    setIntegral_indicator (minor_measurable q T (T/X))] at h
  exact h

theorem mainArcSplit (hq : 0 < q) (hr : 0 ≤ T/X) (ht : 1 ≤ T)
    (hu : 2*(T/X)*q*T*T < 1) (hN : N ≤ ⌊2*X⌋₊) (t : ℝ) (a : ℕ) :
    fullLambda N q a t = mainArcCenters X T t q a N + mainArcMinor X T t q a N := by
  let r := -(T/X)
  let u := Set.Ico r (r+1)
  let v := mainArcUnion q T (T/X)
  let w := u ∩ minorSet X T q
  have hd : Disjoint v w :=
    Set.disjoint_left.mpr fun _ hx hy => ((mainArcUnion_iff hq hr ht hu).mp hx).2 hy.2
  have he : u = v ∪ w := by
    ext x
    simp only [Set.mem_union,Set.mem_inter_iff,v,w,mainArcUnion_iff hq hr ht hu,minorSet,u,r]
    tauto
  have hv : v ⊆ u := fun _ hx => ((mainArcUnion_iff hq hr ht hu).mp hx).1
  have hi : IntegrableOn (mainArcDensity X t q a N) u :=
    (mainArcDensity_continuous X t q a N).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [← mainArcFull hN q a t r,intervalIntegral.integral_of_le (by linarith : r ≤ r+1),
    ← integral_Ico_eq_integral_Ioc,← mainArcUnion_integral hq hr ht hu,
    ← mainArcMinor_shift hq X T t r a N]
  change (∫ x in u, mainArcDensity X t q a N x) =
    (∫ x in v, mainArcDensity X t q a N x) + ∫ x in w, mainArcDensity X t q a N x
  rw [he]
  exact setIntegral_union hd (measurableSet_Ico.inter (minor_measurable q T (T/X)))
    (hi.mono_set hv) (hi.mono_set Set.inter_subset_left)

end

section
variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

/-! ### MainArcMerge -/

def mainArcMinorErrors (T t X : ℝ) (N q : ℕ) (d : ℝ) : Prop :=
  ∀ a, admissible N q a → ‖mainArcMinor X T t q a N‖ ≤ d

lemma mainArcSpacing_eventually (th : θ < 1/2) (P : ℝ) :
    ∀ᶠ X : ℝ in atTop, let T := log X^P;
      ∀ q ∈ moduli X θ, 2*(T/X)*q*T*T < 1 := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_gt_atTop 2),
    major_log_saving th (P*3) 1] with X x1 lg b
  intro T q hq
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have t : (q:ℝ) ≤ X^θ := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
  have h : (q:ℝ)*T^3 ≤ X/log X := by
    rw [rpow_one] at b
    refine le_trans ?_ b
    rw [Real.rpow_mul lp.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]
    exact mul_le_mul_of_nonneg_right t (by unfold T; positivity)
  calc
    _ = ((q:ℝ)*T^3)*(2/X) := by ring
    _ ≤ (X/log X)*(2/X) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2/log X := by field_simp
    _ < _ := (div_lt_iff₀ lp).mpr (by linarith)

lemma mainArcRows_merge {C D : ℝ} (xp : 0 < X) (ht : 1 ≤ T)
    (hu : ∀ q ∈ moduli X θ, 2*(T/X)*q*T*T < 1)
    (hm : rowEstimate (mainArcErrors T t) X θ b C)
    (hn : rowEstimate (mainArcMinorErrors T t) X θ b D) :
    rowEstimate (fullErrors t) X θ b (√(2*C^2+2*D^2)) := by
  obtain ⟨E,he,me⟩ := hm
  obtain ⟨F,hf,mf⟩ := hn
  refine ⟨fun n q => E n q + F n q,?_,?_⟩
  · intro n hN q hq
    refine ⟨add_nonneg (he n hN q hq).1 (hf n hN q hq).1,?_⟩
    intro a ha
    have hr := div_nonneg (zero_le_one.trans ht) xp.le
    rw [mainArcSplit (mem_Icc.mp hq).1 hr ht (hu q hq) (mem_Ioc.mp (mem_filter.mp hN).1).2 t a,
      add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add ((he n hN q hq).2 a ha) ((hf n hN q hq).2 a ha))
  · have h (n : ℕ) : rowError X θ b (fun n q => E n q + F n q) n ^ 2 ≤
        2 * rowError X θ b E n ^ 2 + 2 * rowError X θ b F n ^ 2 := by
      have s := sq_nonneg (rowError X θ b E n - rowError X θ b F n)
      simp only [rowError,mul_add,sum_add_distrib] at s ⊢
      linarith
    refine (sum_le_sum (fun n _ => h n)).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum,Real.sq_sqrt (by positivity)]
    linarith

/-! ### MainArcOutcome -/

def MainArcMinorRowGoal (θ A b P : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, let T := log X^P; ∀ t : ℝ, |t| ≤ T/(2*X) →
    rowEstimate (mainArcMinorErrors T t) X θ b (C*X/log X^(A+2))

/-- The major arcs and all overlap issues are discharged. The remaining input here is
    the minor-arc bound for actual Fourier coefficients, before any Bessel estimate. -/
theorem mainArcFull_of_minor (tp : 0 ≤ θ) (th : θ < 1/2) (bp : 0 ≤ b) (ap : 0 ≤ A)
    (power : (mainArcExponent b:ℝ) + (A+2) ≤ P/2) (hm : MainArcMinorRowGoal θ A b P) :
    FullRowGoal θ A b P := by
  obtain ⟨C,hC,m⟩ := hm
  have d := mainArcRowConstant_pos b
  refine ⟨√(2 * mainArcRowConstant b ^ 2 + 2*C^2),by positivity,?_⟩
  have pp : 0 ≤ P := by linarith [Nat.cast_nonneg (α:=ℝ) (mainArcExponent b)]
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    mainArcRows tp th bp ap power,m,mainArcSpacing_eventually th P] with X x1 lg u v s
  intro t ht
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have r := mainArcRows_merge xp (Real.one_le_rpow lg pp) s (u t ht) (v t ht)
  convert r using 1
  rw [← Real.sqrt_sq (by positivity : 0 ≤
    √(2 * mainArcRowConstant b ^ 2 + 2*C^2)*X/log X^(A+2))]
  congr 1
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

def mainArcMinorCoeff (X T t : ℝ) (q j N : ℕ) :=
  ∫ x in Set.Ioc (0:ℝ) 1 ∩ minorSet X T q,
    primeWave X x * primeWave X (x+j/(q:ℝ)+t) * e (-(N:ℝ)*x)

theorem mainArcMinor_fourier (hq : 0 < q) (hX : 0 < X) (T t : ℝ) (a N : ℕ) :
    mainArcMinor X T t q a N =
      (X:ℂ)^2 / q * ∑ j ∈ range q, e (-(a:ℝ)*j/q) * mainArcMinorCoeff X T t q j N := by
  have h (j : ℕ) : IntegrableOn (fun x : ℝ => e (-(a:ℝ)*j/q) *
      (primeWave X x * primeWave X (x+j/(q:ℝ)+t) * e (-(N:ℝ)*x)))
      (Set.Ioc 0 1 ∩ minorSet X T q) := by
    have h' : Continuous (fun x : ℝ => e (-(a:ℝ)*j/q) *
        (primeWave X x * primeWave X (x+j/(q:ℝ)+t) * e (-(N:ℝ)*x))) := by
      simp_rw [primeWave_eq]
      unfold e
      fun_prop
    exact h'.integrableOn_Icc.mono_set (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self)
  unfold mainArcMinor
  simp_rw [mainArcDensity_normalized hq hX]
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => h j)]
  simp only [mainArcMinorCoeff,integral_const_mul]

/-! ### MainArcBessel -/

open scoped ComplexConjugate

lemma mainArcMinor_max (hq : 0 < q) (hX : 0 < X) (T t : ℝ) (a N : ℕ) :
    ‖mainArcMinor X T t q a N‖ ≤
      X^2/q * ∑ j ∈ range q, ‖mainArcMinorCoeff X T t q j N‖ := by
  rw [mainArcMinor_fourier hq hX,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hX,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ (fun j _ => ?_)) (by positivity)
  rw [norm_mul,norm_e,one_mul]

/-- Complex Bessel estimate on the actual minor set, before any enlargement of q. -/
theorem mainArcMinor_bessel (X T t : ℝ) (q j : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, ‖mainArcMinorCoeff X T t q j n‖^2) ≤
      ∫ x in Set.Ioc (0:ℝ) 1 ∩ minorSet X T q,
        primeSquare X x * primeSquare X (x+j/(q:ℝ)+t) := by
  let U := fun x : ℝ => primeWave X x * primeWave X (x+j/(q:ℝ)+t)
  let F := fun x : ℝ => primeSquare X x * primeSquare X (x+j/(q:ℝ)+t)
  let c := mainArcMinorCoeff X T t q j
  let D := Set.Ioc (0:ℝ) 1 ∩ minorSet X T q
  let f := harmonicSum S (fun n : ℕ => (n:ℤ)) c
  have hd : MeasurableSet D := measurableSet_Ioc.inter (minor_measurable q T (T/X))
  have ds : D ⊆ Set.Ioc 0 1 := Set.inter_subset_left
  have hu : Continuous U := by unfold U; simp_rw [primeWave_eq]; unfold e; fun_prop
  have hf : Continuous f := by unfold f harmonicSum e; fun_prop
  have h : IntegrableOn (fun x => ‖f x‖^2) (Set.Ioc 0 1) :=
    (hf.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh : IntegrableOn (fun x => ‖f x‖^2) D := h.mono_set ds
  have e₁ : (∫ x in D, ‖f x‖^2) ≤ ∑ n ∈ S, ‖c n‖^2 := by
    refine (setIntegral_mono_set h (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ ds)).trans_eq ?_
    simpa only [zero_add,intervalIntegral.integral_of_le zero_le_one]
      using harmonic_parseval S (freq:=fun n : ℕ => (n:ℤ)) Int.ofNat_injective c 0
  have hj (n : ℕ) : IntegrableOn
      (fun x => U x * e (-(n:ℝ)*x) * conj (c n)) D := by
    have cont : Continuous (fun x => U x * e (-(n:ℝ)*x) * conj (c n)) := by unfold e; fun_prop
    exact cont.integrableOn_Icc.mono_set (ds.trans Set.Ioc_subset_Icc_self)
  have e₂ : (∫ x in D, U x * conj (f x)) = ((∑ n ∈ S, ‖c n‖^2 : ℝ):ℂ) := by
    calc
      _ = ∑ n ∈ S, ∫ x in D, U x * e (-(n:ℝ)*x) * conj (c n) := by
        rw [← integral_finsetSum _ (fun n _ => hj n)]
        refine setIntegral_congr_fun hd fun x _ => ?_
        unfold f
        rw [harmonicSum,map_sum,mul_sum]
        exact sum_congr rfl fun n _ => by
          rw [map_mul,← Complex.star_def,← e_neg,Int.cast_natCast,neg_mul]
          ring
      _ = _ := by
        rw [Complex.ofReal_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [integral_mul_const,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
        rfl
  have sq : IntegrableOn F D := minor_integrable X T t q j
  have z : ‖∫ x in D, U x * conj (f x)‖ ≤
      ∫ x in D, (F x + ‖f x‖^2)/2 := by
    refine norm_integral_le_of_norm_le ((sq.add hh).div_const 2) (Eventually.of_forall fun x => ?_)
    have he : F x = ‖U x‖^2 := by unfold F U primeSquare; rw [norm_mul,mul_pow]
    rw [he,norm_mul,Complex.norm_conj]
    nlinarith [sq_nonneg (‖U x‖ - ‖f x‖)]
  rw [e₂,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),integral_div,
    integral_add sq hh] at z
  change (∑ n ∈ S, ‖c n‖^2) ≤ ∫ x in D, F x
  linarith

end

end GoldbachReview
end
