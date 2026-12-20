import G09Samples
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # 10　圆周坐标与分片

在单位周期上统一采样、弧宽与切点。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace GoldbachReview

open Finset
open MeasureTheory

section
open scoped Classical ComplexConjugate Pointwise ContDiff
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ### ArcFourthCounts -/

def arcPair (z : G × G) := z.1+z.2

def arcPairs (W : Finset G) (x : G) : ℝ :=
  ((W ×ˢ W).filter fun z => arcPair z = x).card

theorem arcPairs_square (W : Finset G) :
    (∑ t ∈ W+W, arcPairs W t ^ 2) = (W.addEnergy W : ℝ) := by
  rw [pairEnergy]
  simp only [Nat.cast_sum,Nat.cast_pow,arcPairs,arcPair]
  rfl

theorem arcPairs_shift_sq (W : Finset G) (d : G) :
    (∑ t ∈ W+W, arcPairs W (t+d) ^ 2) ≤ (W.addEnergy W : ℝ) := by
  let T := (W+W).image (· + d)
  have inj : Set.InjOn (· + d) ↑(W+W : Finset G) := fun _ _ _ _ t => add_right_cancel t
  rw [← arcPairs_square,← sum_image (f:=fun t => arcPairs W t ^ 2) inj]
  calc
    _ ≤ ∑ t ∈ T ∪ (W+W), arcPairs W t ^ 2 :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      refine (sum_subset subset_union_right ?_).symm
      intro t _ h
      have e : ((W ×ˢ W).filter fun z => arcPair z = t) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun z hz => h ?_
        obtain ⟨m,rfl⟩ := mem_filter.mp hz
        exact add_mem_add (mem_product.mp m).1 (mem_product.mp m).2
      simp [arcPairs,e]

theorem arcPairs_shift (W : Finset G) (d : G) :
    (∑ t ∈ W+W, arcPairs W t * arcPairs W (t+d)) ≤ (W.addEnergy W : ℝ) := by
  have h : (∑ t ∈ W+W, arcPairs W t * arcPairs W (t+d)) ≤
      ∑ t ∈ W+W, (arcPairs W t^2+arcPairs W (t+d)^2)/2 := by
    refine sum_le_sum fun t _ => ?_
    nlinarith [sq_nonneg (arcPairs W t-arcPairs W (t+d))]
  rw [← sum_div,sum_add_distrib,arcPairs_square] at h
  linarith [arcPairs_shift_sq W d]

theorem arcPairs_delta (W : Finset G) (d : G) :
    (∑ x ∈ W ×ˢ W, ∑ y ∈ W ×ˢ W, if arcPair x - arcPair y = d then (1:ℝ) else 0) ≤
      (W.addEnergy W : ℝ) := by
  have m : ∀ y ∈ W ×ˢ W, arcPair y ∈ W+W :=
    fun _ hy => add_mem_add (mem_product.mp hy).1 (mem_product.mp hy).2
  rw [sum_comm,← sum_fiberwise_of_maps_to m]
  refine le_trans (sum_le_sum ?_) (arcPairs_shift W d)
  intro t _
  have h (y : G × G) (hy : y ∈ (W ×ˢ W).filter fun z => arcPair z = t) :
      (∑ x ∈ W ×ˢ W, if arcPair x - arcPair y = d then (1:ℝ) else 0) =
        arcPairs W (t+d) := by
    simp only [sub_eq_iff_eq_add,(mem_filter.mp hy).2,add_comm d t,← sum_filter,
      sum_const,nsmul_eq_mul,mul_one,arcPairs]
  refine le_trans (sum_le_sum fun y hy => (h y hy).le) ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_rfl

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
variable {f : ℕ}

/-! ### ArcFourthWeights -/

abbrev ArcPairIndex (f : ℕ) := Sample f × Sample f

def arcDelta (x y : ArcPairIndex f) := (arcPair x).2 - (arcPair y).2

lemma arcPair_iff (x y : ArcPairIndex f) (j : ℤ) :
    arcPair x - arcPair y = (0,j) ↔ (arcPair x).1 = (arcPair y).1 ∧ arcDelta x y = j := by
  simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,sub_eq_zero,arcDelta]

theorem arcPairs_decay (W : Finset (Sample f)) :
    (∑ x ∈ W ×ˢ W, ∑ y ∈ W ×ˢ W, if (arcPair x).1 = (arcPair y).1
      then 1/heightWeight (arcDelta x y) else 0) ≤ (W.addEnergy W : ℝ)*heightCost := by
  let U := W ×ˢ W
  let S := (U ×ˢ U).image fun z => arcDelta z.1 z.2
  have p (x : ArcPairIndex f) (hx : x ∈ U) (y : ArcPairIndex f) (hy : y ∈ U) :
      (if (arcPair x).1 = (arcPair y).1 then 1/heightWeight (arcDelta x y) else 0) =
      ∑ j ∈ S, (if arcPair x - arcPair y = (0,j) then (1:ℝ) else 0) * (1/heightWeight j) := by
    have m : arcDelta x y ∈ S := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    rw [sum_eq_single_of_mem _ m]
    · simp [arcPair_iff]
    · intro j _ ne
      simp [arcPair_iff,Ne.symm ne]
  refine le_trans (sum_le_sum fun x hx => sum_le_sum fun y hy => (p x hx y hy).le) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (height_sum S) (Nat.cast_nonneg _))
  rw [mul_sum]
  conv_lhs =>
    arg 2; ext x
    rw [sum_comm (t:=S)]
  rw [sum_comm (t:=S)]
  refine sum_le_sum fun j _ => ?_
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (arcPairs_delta W (0,j)) (by unfold heightWeight; positivity)

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open LixiangAnalyticNumberTheory.DirichletLFunctions

/-! ### ArcFourthNumerators -/

variable {f q : ℕ} {W : Finset (Sample f)} {K : ℤ → ℝ → ℂ}
  {c : Sample f → ℂ} {μ : Measure ℝ} {D H : ℝ}

def arcLift (d : f ∣ q) (z : Sample f) := DirichletCharacter.changeLevel d (ch z)

lemma arcLift_add (d : f ∣ q) (x : ArcPairIndex f) :
    arcLift d (arcPair x) = arcLift d x.1 * arcLift d x.2 := by
  unfold arcLift
  rw [← map_mul]
  rfl

variable [NeZero q]

lemma arcLift_orthogonal (d : f ∣ q) (x y : ArcPairIndex f) :
    (∑ a : ZMod q, arcLift d (arcPair x) a * conj (arcLift d (arcPair y) a)) =
      if (arcPair x).1 = (arcPair y).1 then (q.totient:ℂ) else 0 := by
  have h : arcLift d (arcPair x) = arcLift d (arcPair y) ↔ (arcPair x).1 = (arcPair y).1 := by
    unfold arcLift
    rw [(DirichletCharacter.changeLevel_injective d).eq_iff]
    exact Additive.toMul.injective.eq_iff
  simpa only [h,Complex.star_def] using
    sum_zmod_mul_conj_eq (arcLift d (arcPair x)) (arcLift d (arcPair y))

def arcWave (d : f ∣ q) (W : Finset (Sample f)) (c : Sample f → ℂ) (K : ℤ → ℝ → ℂ)
    (a : ZMod q) (t : ℝ) :=
  ∑ z ∈ W, c z * K z.2 t * arcLift d z a

def arcDuo (c : Sample f → ℂ) (x : ArcPairIndex f) := c x.1 * c x.2

def arcKPair (K : ℤ → ℝ → ℂ) (x : ArcPairIndex f) (t : ℝ) := K x.1.2 t * K x.2.2 t

def arcCross (K : ℤ → ℝ → ℂ) (x y : ArcPairIndex f) (t : ℝ) :=
  arcKPair K x t * conj (arcKPair K y t)

def arcGram (q : ℕ) (c : Sample f → ℂ) (x y : ArcPairIndex f) :=
  arcDuo c x * conj (arcDuo c y) * (if (arcPair x).1 = (arcPair y).1 then (q.totient:ℂ) else 0)

omit [NeZero q] in
lemma arcWave_sq (d : f ∣ q) (a : ZMod q) (t : ℝ) :
    arcWave d W c K a t ^ 2 =
    ∑ x ∈ W ×ˢ W, arcDuo c x * arcKPair K x t * arcLift d (arcPair x) a := by
  rw [sq,arcWave,sum_mul_sum,sum_product]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rw [arcLift_add,MulChar.mul_apply]
  unfold arcDuo arcKPair
  ring

theorem arcWave_fourth (d : f ∣ q) (t : ℝ) :
    ((∑ a : ZMod q, ‖arcWave d W c K a t‖^4 : ℝ):ℂ) =
    ∑ x ∈ W ×ˢ W, ∑ y ∈ W ×ˢ W, arcGram q c x y * arcCross K x y t := by
  have e (a : ZMod q) :
      ((‖arcWave d W c K a t‖^4:ℝ):ℂ) = arcWave d W c K a t ^ 2 * conj (arcWave d W c K a t ^ 2) := by
    rw [Complex.mul_conj',norm_pow,Complex.ofReal_pow,Complex.ofReal_pow,← pow_mul]
  rw [Complex.ofReal_sum]
  simp only [e,arcWave_sq,map_sum,sum_mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun y _ => ?_
  rw [arcGram,← arcLift_orthogonal d,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [map_mul,arcCross]
  ring

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open LixiangAnalyticNumberTheory.DirichletLFunctions

/-! ### ArcFourthIntegral -/

variable {f q : ℕ} {W : Finset (Sample f)} {K : ℤ → ℝ → ℂ}
  {c : Sample f → ℂ} {μ : Measure ℝ} {D H : ℝ}

/-- Analytic input: cancellation after integration, even for unequal height sums. -/
structure ArcKernel (W : Finset (Sample f)) (K : ℤ → ℝ → ℂ) (μ : Measure ℝ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  integrable : ∀ x ∈ W ×ˢ W, ∀ y ∈ W ×ˢ W, Integrable (arcCross K x y) μ
  bound : ∀ x ∈ W ×ˢ W, ∀ y ∈ W ×ˢ W,
    ‖∫ t, arcCross K x y t ∂μ‖ ≤ H * (1/heightWeight (arcDelta x y))

variable [NeZero q]

def arcFourth (d : f ∣ q) (W : Finset (Sample f)) (c : Sample f → ℂ) (K : ℤ → ℝ → ℂ)
    (μ : Measure ℝ) : ℝ :=
  ∫ t, ∑ a : ZMod q, ‖arcWave d W c K a t‖^4 ∂μ

lemma arcFourth_nonneg (d : f ∣ q) : 0 ≤ arcFourth d W c K μ :=
  integral_nonneg (fun _ => sum_nonneg (fun _ _ => by positivity))

lemma ArcKernel.expand (k : ArcKernel W K μ H) (d : f ∣ q) (c : Sample f → ℂ) :
    (arcFourth d W c K μ:ℂ) =
      ∑ x ∈ W ×ˢ W, ∑ y ∈ W ×ˢ W, arcGram q c x y * ∫ t, arcCross K x y t ∂μ := by
  have h (x : ArcPairIndex f) (hx : x ∈ W ×ˢ W) (y : ArcPairIndex f) (hy : y ∈ W ×ˢ W) :
      Integrable (fun t => arcGram q c x y * arcCross K x y t) μ :=
    (k.integrable x hx y hy).const_mul _
  rw [arcFourth,← integral_complex_ofReal]
  simp only [arcWave_fourth]
  rw [integral_finsetSum _ (fun x hx => integrable_finsetSum _ (h x hx))]
  refine sum_congr rfl fun x hx => ?_
  rw [integral_finsetSum _ (h x hx)]
  exact sum_congr rfl fun y _ => integral_const_mul _ _

omit [NeZero q] in
lemma arcDuo_bound (cap : ∀ z ∈ W, ‖c z‖ ≤ D) {x : ArcPairIndex f} (hx : x ∈ W ×ˢ W) :
    ‖arcDuo c x‖ ≤ D^2 := by
  obtain ⟨a,b⟩ := mem_product.mp hx
  rw [arcDuo,norm_mul,sq]
  exact mul_le_mul (cap _ a) (cap _ b) (norm_nonneg _) ((norm_nonneg _).trans (cap _ a))

omit [NeZero q] in
lemma ArcKernel.term (k : ArcKernel W K μ H) (q : ℕ) (cap : ∀ z ∈ W, ‖c z‖ ≤ D)
    (x : ArcPairIndex f) (hx : x ∈ W ×ˢ W) (y : ArcPairIndex f) (hy : y ∈ W ×ˢ W) :
    ‖arcGram q c x y * ∫ t, arcCross K x y t ∂μ‖ ≤
    (q.totient:ℝ)*D^4*H *
      (if (arcPair x).1 = (arcPair y).1 then 1/heightWeight (arcDelta x y) else 0) := by
  by_cases e : (arcPair x).1 = (arcPair y).1
  · simp only [arcGram,e,ite_true,norm_mul,Complex.norm_conj,Complex.norm_natCast]
    have p := mul_le_mul (arcDuo_bound cap hx) (arcDuo_bound cap hy)
      (norm_nonneg _) (sq_nonneg _)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _))
      (k.bound x hx y hy) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · simp [arcGram,e]

theorem ArcKernel.fourth (k : ArcKernel W K μ H) (d : f ∣ q) (cap : ∀ z ∈ W, ‖c z‖ ≤ D) :
    arcFourth d W c K μ ≤ (q.totient:ℝ)*D^4*H * ((W.addEnergy W:ℝ)*heightCost) := by
  rw [← Real.norm_of_nonneg (arcFourth_nonneg d),← Complex.norm_real,k.expand]
  have p := k.nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (arcPairs_decay W)
    (by positivity : 0 ≤ (q.totient:ℝ)*D^4*H))
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun x hx => ?_
  rw [mul_sum]
  exact norm_sum_le_of_le _ (k.term q cap x hx)

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff

/-! ### ArcFourthScale -/

set_option maxRecDepth 4000
open Real
variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}

def arcCharge (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X : ℝ) (q : ℕ) (g : Sample f → ℂ) (z : Sample f) :=
  boxCoeff s k a c X z * g z / (q.totient : ℂ)

lemma arc_normalize {p f q X F V H Y R : ℝ} (p₁ : 0 < p) (f₁ : 0 < f) (q₁ : 0 < q)
    (xp : 0 < X) (fp : 0 < F) (vp : 0 < V) :
    p * (1024*V/X * √f / p)^4 * (H/F) * (Y*R^2 * heightCost) =
      (q/p)^3 * (f/q)^3 * (1024^4*heightCost*H) *
        (Y/(X^2/V^2) * (R^2/(f*F*(X^2/V^2)))) := by
  rw [div_pow,mul_pow,show (√f)^4 = f^2 by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt f₁.le]]
  field_simp

variable [NeZero f]

lemma BoxOutcome.arc_charge (r : BoxOutcome f J s k a hc X (f*F) δ θ ν σ A)
    (xp : 0 < X) (cap : ∀ z ∈ sampleLayer f J s k a hc X u, ‖g z‖ ≤ √f)
    (q : ℕ) (z : Sample f) (hz : z ∈ sampleLayer f J s k a hc X u) :
    ‖arcCharge s k a c X q g z‖ ≤ 1024*(∏ i ∈ s, threshold X u i)/X * √f / q.totient := by
  obtain ⟨p,t,_⟩ := r.layers u ⟨z,hz⟩
  have y := prod_pos p.vpos
  rw [arcCharge,norm_div,norm_mul,Complex.norm_natCast,coeff_norm xp]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine mul_le_mul (div_le_div_of_nonneg_right ?_ xp.le) (cap z hz) (norm_nonneg _) (by positivity)
  refine (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i hi => (t z hz i hi).le)).trans ?_
  rw [prod_mul_distrib,prod_const]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) p.small).trans (by norm_num)) y.le

variable [NeZero q]

/-- Equation (22) before absorbing q/φ(q). The hypotheses are precisely the
    four-kernel integral bound H/F and the Gauss sum bound on this layer. -/
theorem BoxOutcome.arc_layer (r : BoxOutcome f J s k a hc X (f*F) δ θ ν σ A)
    (xp : 0 < X) (fp : 0 < F) (d : f ∣ q) (left : u ∈ leftKeys s k X (f*F) σ)
    (h : ArcKernel (sampleLayer f J s k a hc X u) K μ (H/F))
    (cap : ∀ z ∈ sampleLayer f J s k a hc X u, ‖g z‖ ≤ √f) :
    arcFourth d (sampleLayer f J s k a hc X u) (arcCharge s k a c X q g) K μ ≤
    ((q:ℝ)/q.totient)^3 * ((f:ℝ)/q)^3 * (1024^4*heightCost*H) *
      remainderCost s k a hc f J X F σ u := by
  rcases (sampleLayer f J s k a hc X u).eq_empty_or_nonempty with e|ne
  · simp [e,arcFourth,arcWave,remainderCost]
  have p := (r.layers u ne).1
  have v := prod_pos p.vpos
  have t : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  refine (h.fourth d (r.arc_charge xp cap q)).trans_eq ?_
  rw [(radiusFacts ne).2.2.1]
  simp only [remainderCost,left,ite_true,quota]
  exact arc_normalize t (Nat.cast_pos.mpr (NeZero.pos f)) (Nat.cast_pos.mpr (NeZero.pos q)) xp fp v

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
open scoped ArithmeticFunction.zeta
variable {ι : Type*}

/-! ### CircleParseval -/

def harmonicSum (s : Finset ι) (freq : ι → ℤ) (c : ι → ℂ) (x : ℝ) :=
  ∑ i ∈ s, c i * e (freq i * x)

lemma harmonic_square (s : Finset ι) (freq : ι → ℤ) (c : ι → ℂ) (x : ℝ) :
    (↑(‖harmonicSum s freq c x‖^2):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * e (((freq i - freq j : ℤ):ℝ)*x) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,harmonicSum,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,← Complex.star_def,← e_neg,Int.cast_sub,sub_mul,sub_eq_add_neg,e_add]
  ring

lemma wave_orth (a : ℝ) (m : ℤ) :
    ∫ x in a..(a+1), e (m*x) = if m = 0 then 1 else 0 := by
  refine (integral_add_one_eq_of_periodic (fun x : ℝ => e (m*x)) ?_ a).trans
    (integral_e_int_mul m)
  intro x
  simp only [mul_add,mul_one,e_add_int]

/-- Normalized period one. Integer frequencies may be negative. -/
theorem harmonic_parseval (s : Finset ι) {freq : ι → ℤ} (inj : Function.Injective freq)
    (c : ι → ℂ) (a : ℝ) :
    (∫ x in a..(a+1), ‖harmonicSum s freq c x‖^2) = ∑ i ∈ s, ‖c i‖^2 := by
  classical
  apply Complex.ofReal_injective
  let t := fun (i j : ι) (x : ℝ) => c i * conj (c j) * e (((freq i - freq j : ℤ):ℝ)*x)
  have ht (i j : ι) : Continuous (t i j) := by unfold t e; fun_prop
  have hu (i : ι) : Continuous (fun x => ∑ j ∈ s, t i j x) :=
    continuous_finsetSum s fun j _ => ht i j
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [harmonic_square]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hu i).intervalIntegrable _ _),
    Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (ht i j).intervalIntegrable _ _)]
  simp only [t,intervalIntegral.integral_const_mul,wave_orth,sub_eq_zero,
    inj.eq_iff,mul_ite,mul_one,mul_zero]
  simp [hi,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter

/-! ### CircleSampling -/

def primeLine (X : ℝ) (n : ℕ) := (ArithmeticFunction.vonMangoldt n:ℂ) / (X:ℂ)
def primeWave (X x : ℝ) :=
  harmonicSum (Ioc 0 ⌊2*X⌋₊) (fun n : ℕ => (n:ℤ)) (primeLine X) x

variable {X : ℝ}

lemma primeWave_eq (X x : ℝ) :
    primeWave X x = (∑ n ∈ Icc 1 ⌊2*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
      e (n*x)) / (X:ℂ) := by
  rw [primeWave,harmonicSum,sum_div]
  have l : Ioc 0 ⌊2*X⌋₊ = Icc 1 ⌊2*X⌋₊ := by ext n; simp only [mem_Ioc,mem_Icc]; omega
  rw [l]
  refine sum_congr rfl fun n _ => ?_
  simp only [primeLine,Int.cast_natCast]
  ring

theorem prime_mass (x : 1 ≤ X) :
    (∑ n ∈ Ioc 0 ⌊2*X⌋₊, ‖primeLine X n‖^2) ≤ 2*log (2*X)^2 / X := by
  have p : 0 < X := by linarith
  have u := Nat.floor_le (by positivity : 0 ≤ 2*X)
  calc
    _ ≤ ∑ _n ∈ Ioc 0 ⌊2*X⌋₊, (log (2*X) / X)^2 := by
      refine sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      obtain ⟨l,h⟩ := mem_Ioc.mp hn
      rw [primeLine,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos p]
      exact div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
        (log_le_log (by positivity) ((Nat.cast_le.mpr h).trans u))) p.le
    _ ≤ 2*X*(log (2*X)/X)^2 := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
      exact mul_le_mul_of_nonneg_right u (sq_nonneg _)
    _ = _ := by field_simp

lemma prime_twist (X x t : ℝ) :
    primeWave X (x+t) = trigPoly (fun n => primeLine X n * e (n*x)) 0 ⌊2*X⌋₊ t := by
  simp only [primeWave,harmonicSum,trigPoly,zero_add,Int.cast_natCast,mul_add,e_add]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm t,mul_assoc]

def fareyMass (Q : ℕ) (P : ℝ → ℂ) (x : ℝ) :=
  ∑ q ∈ Icc 1 Q, ∑ a ∈ range q with a.Coprime q, ‖P (x + a/(q:ℝ))‖^2

theorem translation_mass (x : 1 ≤ X) (t : ℝ) (Q : ℕ) :
    fareyMass Q (primeWave X) t ≤ (2*X+(Q:ℝ)^2) * (2*log (2*X)^2/X) := by
  have p : 0 < X := by linarith
  have h := farey_large_sieve_add_sq (fun n => primeLine X n * e (n*t)) 0 ⌊2*X⌋₊ Q
  simp only [norm_mul,norm_e,mul_one,zero_add] at h
  unfold fareyMass
  simp_rw [prime_twist X t]
  exact h.trans (mul_le_mul (add_le_add_left (Nat.floor_le (by positivity)) _)
    (prime_mass x) (by positivity) (by positivity))

theorem sampling5 (x : 1 ≤ X) (t : ℝ) {Q : ℕ} (q : (Q:ℝ)^2 ≤ X) :
    X*(∫ y in (0:ℝ)..1, ‖primeWave X y‖^2) + fareyMass Q (primeWave X) t ≤
      8*log (2*X)^2 := by
  have p : 0 < X := by linarith
  have m := harmonic_parseval (Ioc 0 ⌊2*X⌋₊)
    (freq:=fun n : ℕ => (n:ℤ)) Nat.cast_injective (primeLine X) 0
  rw [zero_add] at m
  unfold primeWave
  rw [m]
  refine (add_le_add (mul_le_mul_of_nonneg_left (prime_mass x) p.le)
    (translation_mass x t Q)).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith : 2*X+(Q:ℝ)^2 ≤ 3*X) (by positivity))).trans_eq ?_
  field_simp
  ring

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {X x : ℝ}

/-! ### CircleFraction -/

/-- Representatives in [0,1] allow the right endpoint 1/1 as well as 0/1. -/
lemma arc_rational (xp : 1 ≤ X) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ r.den ≤ ⌊√X⌋₊ ∧
      |X*(x-r)| * r.den ≤ √X := by
  have p : 0 < X := by linarith
  have sh : 1 ≤ √X := Real.one_le_sqrt.mpr xp
  let n := ⌊√X⌋₊
  have h : 0 < n := (Nat.one_le_floor_iff _).mpr sh
  obtain ⟨r,a,b⟩ := Real.exists_rat_abs_sub_le_and_den_le x h
  have d := r.den_pos
  have v : 0 < (r.den:ℝ) := by positivity
  have m : |x-r| *r.den ≤ 1/((n:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)] 
    have m₀ := (le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)*r.den)).mp a
    rwa [mul_assoc,mul_comm (r.den:ℝ)]
  have t : |x-r| *r.den < 1 := m.trans_lt (by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(show (0:ℝ) < n by positivity)])
  rw [Rat.cast_def] at t
  have z : |x*r.den-r.num| < 1 := by
    rw [show x*r.den-r.num = (x-(r.num:ℝ)/r.den)*r.den by rw [sub_mul,div_mul_cancel₀ _ v.ne'], abs_mul,abs_of_pos v]
    exact t
  obtain ⟨l,u⟩ := _root_.abs_lt.mp z
  have lo : (-1:ℤ) < r.num := by
    exact_mod_cast (by linarith [mul_nonneg hx.1 v.le] : (-1:ℝ) < r.num)
  have up : r.num < (r.den:ℤ)+1 := by
    exact_mod_cast (by linarith [mul_le_of_le_one_left v.le hx.2] : (r.num:ℝ) < r.den+1)
  refine ⟨r,Rat.num_nonneg.mp (by omega),?_,b,?_⟩
  · have r1 : (r:ℝ) ≤ 1 := by
      rw [Rat.cast_def,div_le_iff₀ v,one_mul]
      exact_mod_cast (show r.num ≤ (r.den:ℤ) by omega)
    exact_mod_cast r1
  · rw [abs_mul,abs_of_pos p,mul_assoc]
    refine (mul_le_mul_of_nonneg_left m p.le).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_one]
    exact (Real.mul_self_sqrt p.le).symm.le.trans
      (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity))

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter

/-! ### CircleAtlas -/

abbrev ArcIndex := ℕ × ℕ

def arcList (X : ℝ) :=
  (Icc 1 ⌊√X⌋₊ ×ˢ Icc 0 ⌊√X⌋₊).filter fun p => p.2 ≤ p.1 ∧ p.2.Coprime p.1

def arcOffsetX (X : ℝ) (p : ArcIndex) (x : ℝ) := X*(x-(p.2:ℝ)/p.1)
def arcRegion (X : ℝ) (p : ArcIndex) :=
  {x : ℝ | |arcOffsetX X p x| * p.1 ≤ √X}

variable {x X : ℝ} {p : ArcIndex}

lemma arcList_iff : p ∈ arcList X ↔
    (1 ≤ p.1 ∧ (p.1:ℝ) ≤ √X) ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1 := by
  simp only [arcList,mem_filter,mem_product,mem_Icc,Nat.le_floor_iff (sqrt_nonneg X)]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Nat.zero_le _,
    (Nat.cast_le.mpr h.2.1).trans h.1.2⟩,h.2⟩⟩

lemma arc_count (xp : 1 ≤ X) : ((arcList X).card:ℝ) ≤ 2*X := by
  have sp := one_le_sqrt.mpr xp
  refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
  rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.sub_zero]
  push_cast
  have l := Nat.floor_le (sqrt_nonneg X)
  exact (mul_le_mul l (by linarith : (⌊√X⌋₊:ℝ)+1 ≤ 2*√X)
    (by positivity) (sqrt_nonneg _)).trans_eq (by rw [← mul_assoc,mul_comm (√X) 2,
      mul_assoc,mul_self_sqrt (by linarith)])

lemma arc_cover (xp : 1 ≤ X) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ p ∈ arcList X, x ∈ arcRegion X p := by
  obtain ⟨r,l,h,t,m⟩ := arc_rational xp hx
  have e : (r:ℝ) = (r.num.natAbs:ℝ)/r.den := by
    have a : r.num = (r.num.natAbs:ℤ) := (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr l)).symm
    rw [Rat.cast_def]
    have z := congrArg (fun k : ℤ => (k:ℝ)) a
    simp only [Int.cast_natCast] at z
    rw [z]
  rw [e] at m
  have a : r.num.natAbs ≤ r.den := by
    have u : (r:ℝ) ≤ 1 := by exact_mod_cast h
    have hp := r.den_pos
    rw [e,div_le_iff₀ (by positivity),one_mul] at u
    exact_mod_cast u
  exact ⟨(r.den,r.num.natAbs),arcList_iff.mpr ⟨⟨r.den_pos,
    (Nat.le_floor_iff (sqrt_nonneg X)).mp t⟩,a,r.reduced⟩,m⟩

def firstArc (X : ℝ) (p : ArcIndex) :=
  arcRegion X p ∩ ⋂ z ∈ (arcList X).filter (fun z => Nat.pair z.1 z.2 < Nat.pair p.1 p.2),
    (arcRegion X z)ᶜ

lemma firstArc_iff : x ∈ firstArc X p ↔ x ∈ arcRegion X p ∧
    ∀ z ∈ arcList X, x ∈ arcRegion X z → Nat.pair p.1 p.2 ≤ Nat.pair z.1 z.2 := by
  simp only [firstArc,Set.mem_inter_iff,Set.mem_iInter,mem_filter,Set.mem_compl_iff]
  constructor
  · exact fun h => ⟨h.1,fun z hz a => le_of_not_gt fun l => h.2 z ⟨hz,l⟩ a⟩
  · exact fun h => ⟨h.1,fun z hz a => not_lt.mpr (h.2 z hz.1 a) hz.2⟩

theorem unique_arc (xp : 1 ≤ X) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃! p, p ∈ arcList X ∧ x ∈ firstArc X p := by
  let S := (arcList X).filter fun p => x ∈ arcRegion X p
  obtain ⟨y,hy,b⟩ := arc_cover xp hx
  obtain ⟨p,hp,m⟩ := exists_min_image S (fun z => Nat.pair z.1 z.2)
    ⟨y,mem_filter.mpr ⟨hy,b⟩⟩
  obtain ⟨hp,t⟩ := mem_filter.mp hp
  refine ⟨p,⟨hp,firstArc_iff.mpr ⟨t,fun z hz l => m z (mem_filter.mpr ⟨hz,l⟩)⟩⟩,?_⟩
  rintro z ⟨hz,a⟩
  obtain ⟨u,r⟩ := firstArc_iff.mp a
  have eq := le_antisymm (r p hp t) (m z (mem_filter.mpr ⟨hz,u⟩))
  simpa using congrArg Nat.unpair eq

lemma measurable_firstArc (X : ℝ) (p : ArcIndex) : MeasurableSet (firstArc X p) := by
  have h (z : ArcIndex) : MeasurableSet (arcRegion X z) :=
    measurableSet_le (by unfold arcOffsetX; fun_prop) measurable_const
  exact (h p).inter (MeasurableSet.biInter (countable_toSet _) fun z _ => (h z).compl)

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {x X : ℝ} {p : ArcIndex} {i : ℕ}

/-! ### ArcTiles -/

def scaleTile (X : ℝ) (p : ArcIndex) (i : ℕ) := firstArc X p ∩
  {x | (2:ℝ)^i ≤ max 1 |arcOffsetX X p x| ∧ max 1 |arcOffsetX X p x| < (2:ℝ)^(i+1)}

lemma tile_measurable (X : ℝ) (p : ArcIndex) (i : ℕ) :
    MeasurableSet (scaleTile X p i) := by
  have m : Measurable (fun x => max 1 |arcOffsetX X p x|) := by unfold arcOffsetX; fun_prop
  exact (measurable_firstArc _ _).inter ((measurableSet_le measurable_const m).inter
    (measurableSet_lt m measurable_const))

lemma tile_size (hp : p ∈ arcList X) (t : x ∈ scaleTile X p i) :
    (p.1:ℝ)*2^i ≤ √X := by
  obtain ⟨⟨_,q⟩,_⟩ := arcList_iff.mp hp
  have l : |arcOffsetX X p x| * p.1 ≤ √X := (firstArc_iff.mp t.1).1
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right t.2.1 (Nat.cast_nonneg _)).trans ?_
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _),one_mul]
  exact max_le q l

lemma tile_bounds (t : x ∈ scaleTile X p i) :
    |arcOffsetX X p x| < 2 * (2:ℝ)^i ∧ (i ≠ 0 → (2:ℝ)^i ≤ |arcOffsetX X p x|) := by
  refine ⟨(le_max_right 1 _).trans_lt ?_,fun h => ?_⟩
  · rw [mul_comm,← pow_succ]
    exact t.2.2
  · exact (le_max_iff.mp t.2.1).resolve_left
      (not_le.mpr (one_lt_pow₀ (by norm_num : (1:ℝ)<2) h))

lemma tile_index (xp : 1 ≤ X) (hp : p ∈ arcList X) (t : x ∈ scaleTile X p i) :
    i ∈ range (depth X + 1) := by
  have a : 1 ≤ (p.1:ℝ) := by exact_mod_cast (arcList_iff.mp hp).1.1
  have b := (le_mul_of_one_le_left (by positivity) a).trans (tile_size hp t)
  have r : √X ≤ X := by rw [sqrt_eq_rpow]; exact rpow_le_self_of_one_le xp (by norm_num)
  apply mem_range.mpr
  by_contra! h
  have up : (2:ℝ)^depth X ≤ 2^i :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [depth_enough (by linarith : 0 < X)]

lemma tile_unique {z : ArcIndex} {k : ℕ} (xp : 1 ≤ X) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ arcList X) (t : x ∈ scaleTile X p i)
    (hz : z ∈ arcList X) (a : x ∈ scaleTile X z k) : z = p ∧ k = i := by
  have e := (unique_arc xp hx).unique ⟨hz,a.1⟩ ⟨hp,t.1⟩
  subst z
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy k i with l|b|r
  · exact False.elim ((t.2.1.trans_lt a.2.2).not_ge (pow_le_pow_right₀ (by norm_num) l))
  · exact b
  · exact False.elim ((a.2.1.trans_lt t.2.2).not_ge (pow_le_pow_right₀ (by norm_num) r))

theorem tile_cover (xp : 1 ≤ X) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ p ∈ arcList X, ∃ i ∈ range (depth X+1), x ∈ scaleTile X p i := by
  obtain ⟨p,⟨hp,t⟩,_⟩ := unique_arc xp hx
  let v := max 1 |arcOffsetX X p x|
  have vp : 1 ≤ v := le_max_left _ _
  have vn : 0 < ⌊v⌋₊ := (Nat.one_le_floor_iff _).mpr vp
  let i := Nat.log 2 ⌊v⌋₊
  have l : (2:ℝ)^i ≤ v := by
    refine le_trans ?_ (Nat.floor_le (zero_le_one.trans vp))
    exact_mod_cast Nat.pow_log_le_self 2 vn.ne'
  have u : v < (2:ℝ)^(i+1) := by
    have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊v⌋₊
    rw [Nat.floor_lt (zero_le_one.trans vp)] at b
    push_cast at b
    exact b
  have m : x ∈ scaleTile X p i := ⟨t,l,u⟩
  exact ⟨p,hp,i,tile_index xp hp m,m⟩

end

end GoldbachReview
end
