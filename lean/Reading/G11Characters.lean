import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.DirichletLFunctions.GaussSums
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.AdditiveNumberTheory.PageExceptionalWeights
import G10Arcs

/-! # 11　特征展开

使用 Gauss 和与 Mellin 变换，把素数指数和写成核的叠加。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace GoldbachReview

open Finset
open MeasureTheory

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

/-! ### GaussSources -/

/-- There is one source per character at level q, including level one. -/
def arcSources (q : ℕ) : Finset Source :=
  q.divisors.sigma fun f => (univ : Finset (DirichletCharacter ℂ f)).filter
    (fun χ => χ.IsPrimitive)

def arcChar (q : ℕ) (s : Source) : DirichletCharacter ℂ q :=
  if h : s.1 ∣ q then raised s h else 1

def arcFactor (q a : ℕ) [NeZero q] (s : Source) : ℂ :=
  arcChar q s a * shiftedGaussSum (arcChar q s)⁻¹ 1 / (q.totient:ℂ)

lemma arcSources_mem : s ∈ arcSources q ↔ s.1 ∣ q ∧ s.2.IsPrimitive := by
  simp [arcSources,Nat.mem_divisors,NeZero.ne q]

omit [NeZero q] in
lemma arcChar_eq (hs : s.1 ∣ q) : arcChar q s = raised s hs := dite_eq_left hs

theorem arcChar_inj (q : ℕ) [NeZero q] :
    Set.InjOn (arcChar q) (arcSources q : Set Source) := by
  intro x hx y hy h
  obtain ⟨dx,px⟩ := arcSources_mem.mp hx
  obtain ⟨dy,py⟩ := arcSources_mem.mp hy
  rw [arcChar_eq dx,arcChar_eq dy] at h
  exact primitive_unique px py dx dy h

theorem arcChar_surj (χ : DirichletCharacter ℂ q) :
    ∃ s ∈ arcSources q, arcChar q s = χ := by
  let u : Source := ⟨χ.conductor,χ.primitiveCharacter⟩
  have d : u.1 ∣ q := χ.conductor_dvd_level
  refine ⟨u,arcSources_mem.mpr ⟨d,χ.primitiveCharacter_isPrimitive⟩,?_⟩
  rw [arcChar_eq d]
  exact χ.changeLevel_primitiveCharacter

theorem sum_arcSources {A : Type*} [AddCommMonoid A] (g : DirichletCharacter ℂ q → A) :
    (∑ s ∈ arcSources q, g (arcChar q s)) = ∑ χ, g χ :=
  sum_bij (fun s _ => arcChar q s) (fun _ _ => mem_univ _)
    (fun _ hx _ hy h => arcChar_inj q hx hy h)
    (fun χ _ => by obtain ⟨u,d,h⟩ := arcChar_surj χ; exact ⟨u,d,h⟩) (fun _ _ => rfl)

theorem card_arcSources (q : ℕ) [NeZero q] : (arcSources q).card = q.totient := by
  have h := sum_arcSources (q:=q) (fun _ => (1:ℕ))
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using h

lemma arcChar_conductor (hs : s ∈ arcSources q) : (arcChar q s).conductor = s.1 := by
  obtain ⟨d,p⟩ := arcSources_mem.mp hs
  rw [arcChar_eq d,raised,DirichletCharacter.conductor_changeLevel]
  exact p

lemma arcGauss_bound (hs : s ∈ arcSources q) :
    ‖shiftedGaussSum (arcChar q s)⁻¹ 1‖ ≤ √(s.1:ℝ) := by
  rw [norm_gaussSum_one_eq,DirichletCharacter.conductor_inv,arcChar_conductor hs]
  split
  · exact le_rfl
  · exact sqrt_nonneg _

theorem arcFactor_bound (hs : s ∈ arcSources q) (a : ℕ) :
    ‖arcFactor q a s‖ ≤ √(s.1:ℝ)/(q.totient:ℝ) := by
  rw [arcFactor,norm_div,norm_mul,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (mul_le_of_le_one_left (norm_nonneg _) ((arcChar q s).norm_le_one _)).trans
    (arcGauss_bound hs)

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Real

/-! ### ArcFourthGauss -/

variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}

open LixiangAnalyticNumberTheory.DirichletLFunctions

def arcGaussWeights (q : ℕ) [NeZero q] (z : Sample f) :=
  shiftedGaussSum (arcChar q (toSource z).1)⁻¹ 1

/-- The contribution for one conductor and one layer, over all numerators.
    Nonunits have zero contribution. -/
def arcResponse (q : ℕ) [NeZero q] (W : Finset (Sample f)) (b : Sample f → ℂ)
    (K : ℤ → ℝ → ℂ) (x : ZMod q) (t : ℝ) :=
  ∑ z ∈ W, arcFactor q x.val (toSource z).1 * b z * K z.2 t

variable [NeZero q]

lemma arcWave_response (d : f ∣ q) (W : Finset (Sample f))
    (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ) (c : Cutoff) (X : ℝ)
    (x : ZMod q) (t : ℝ) :
    arcResponse q W (boxCoeff s k a c X) K x t =
    arcWave d W (arcCharge s k a c X q (arcGaussWeights q)) K x t := by
  refine sum_congr rfl fun z _ => ?_
  have e : arcChar q (toSource z).1 = arcLift d z := arcChar_eq (s:=(toSource z).1) d
  rw [arcCharge,arcGaussWeights,arcFactor,ZMod.natCast_zmod_val,e]
  ring

variable [NeZero f]

def arcLayerIntegral (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (f q : ℕ) [NeZero f] [NeZero q] (J : ℕ) (X : ℝ)
    (u : Indices s) (K : ℤ → ℝ → ℂ) (μ : Measure ℝ) :=
  ∫ t, ∑ x : ZMod q, ‖arcResponse q (sampleLayer f J s k a hc X u)
    (boxCoeff s k a c X) K x t‖^4 ∂μ

set_option maxRecDepth 4000 in
theorem BoxOutcome.arc22 (r : BoxOutcome f J s k a hc X (f*F) δ θ ν σ A)
    (xp : 0 < X) (fp : 0 < F) (d : f ∣ q) (left : u ∈ leftKeys s k X (f*F) σ)
    (h : ArcKernel (sampleLayer f J s k a hc X u) K μ (H/F)) :
    arcLayerIntegral s k a hc f q J X u K μ ≤
    ((q:ℝ)/q.totient)^3 * ((f:ℝ)/q)^3 * (1024^4*heightCost*H) *
      remainderCost s k a hc f J X F σ u := by
  have cap : ∀ z ∈ sampleLayer f J s k a hc X u, ‖arcGaussWeights q z‖ ≤ √f := by
    intro z hz
    have m := (mem_filter.mp (mem_filter.mp hz).1).1
    have p := (significant_iff.mp m).2.1
    have t : (toSource z).1 ∈ arcSources q := arcSources_mem.mpr ⟨d,p⟩
    exact arcGauss_bound t
  simp only [arcLayerIntegral,arcWave_response d]
  exact r.arc_layer xp fp d left h cap

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Real

/-! ### ArcFourthMultiples -/

variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}

open LixiangAnalyticNumberTheory.AdditiveNumberTheory

theorem arc_cubic_sum (hf : 0 < f) (M : ℕ) :
    (∑ i ∈ range M, ((f:ℝ)/((f*(i+1):ℕ):ℝ))^3) ≤ heightCost := by
  have l := height_sum ((range M).image fun j : ℕ => (j:ℤ))
  have d : Function.Injective (fun j : ℕ => (j:ℤ)) := Nat.cast_injective
  rw [sum_image d.injOn] at l
  refine le_trans (sum_le_sum ?_) l
  intro i _
  have p : 0 < (f:ℝ) := by exact_mod_cast hf
  simp only [heightWeight,Int.cast_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) ]
  rw [show (f:ℝ)/((f:ℝ)*(i+1)) = 1/((i:ℝ)+1) by field_simp,div_pow,one_pow,add_comm (1:ℝ)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ (i:ℝ)+1) (by decide : (2:ℕ) ≤ 3))

lemma arc_denominator (xp : 1 < X) (fp : 1 ≤ F) (hq : 0 < q) (m : q ≤ maxSource X F) :
    ((q:ℝ)/q.totient)^3 ≤ (6*(1+log X))^3 := by
  have a : (q:ℝ) ≤ X :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) fp).trans
      ((from_window xp fp m).trans (rpow_le_self_of_one_le xp.le (by norm_num)))
  have b := log_le_log (Nat.cast_pos.mpr hq) a
  exact pow_le_pow_left₀ (by positivity)
    ((div_totient_le_six_mul_log hq).trans (by linarith)) _

def arcLoss (X H : ℝ) :=
  (6*(1+log X))^3 * heightCost * (1024^4*heightCost*H)

lemma arcLoss_nonneg (xp : 1 < X) (hp : 0 ≤ H) : 0 ≤ arcLoss X H := by
  have h := log_pos xp
  have a : 0 < heightCost := zero_lt_one.trans_le heightCost_one
  unfold arcLoss
  positivity

theorem arc_multiples (xp : 1 < X) (fp : 1 ≤ F) (hf : 0 < f) (hp : 0 ≤ H) {R : ℝ} (rp : 0 ≤ R)
    {T : ℕ → ℝ} (b : ∀ i ∈ range (maxSource X F / f),
      let q := f * (i+1)
      T i ≤ ((q:ℝ)/q.totient)^3 * ((f:ℝ)/q)^3 * (1024^4*heightCost*H) * R) :
    (∑ i ∈ range (maxSource X F / f), T i) ≤ arcLoss X H * R := by
  have l := log_pos xp
  have p : 0 < heightCost := zero_lt_one.trans_le heightCost_one
  have a := arc_cubic_sum hf (maxSource X F/f)
  unfold arcLoss
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity)) rp)
  rw [mul_sum,sum_mul,sum_mul]
  refine sum_le_sum fun i hi => (b i hi).trans ?_
  have q : f*(i+1) ≤ maxSource X F := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hf).mp (mem_range.mp hi)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (arc_denominator xp fp (by positivity) q) (by positivity))
    (by positivity)) rp

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Real

/-! ### ArcFourthTotals -/

variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}

def arcRestAt (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (f : ℕ) [NeZero f] (J : ℕ) (X F σ : ℝ)
    (u : Indices s) (K : ℤ → ℝ → ℂ) (μ : Measure ℝ) :=
  if u ∈ leftKeys s k X (f*F) σ then
    ∑ i ∈ range (maxSource X F / f), arcLayerIntegral s k a hc f (f*(i+1)) J X u K μ
  else 0

def arcRestTotal (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B σ : ℝ) (K : ℤ → ℝ → ℂ) (μ : Measure ℝ) :=
  ∑ n ∈ range (maxSource X F), ∑ u ∈ indexSet s (lastLevel X),
    arcRestAt s k a hc (n+1) (windowHeight X F B) X F σ u K μ

lemma remainderCost_nonneg [NeZero f] (fp : 1 ≤ F) :
    0 ≤ remainderCost s k a hc f J X F σ u := by
  have t := zero_le_one.trans fp
  unfold remainderCost
  dsimp only
  split
  · unfold quota
    positivity
  · exact le_rfl

set_option maxRecDepth 4000 in
theorem BoxOutcome.arc_multiples_bound [NeZero f]
    (r : BoxOutcome f J s k a hc X (f*F) δ θ ν σ A)
    (xp : 1 < X) (fp : 1 ≤ F) (hp : 0 ≤ H)
    (h : u ∈ leftKeys s k X (f*F) σ →
      ArcKernel (sampleLayer f J s k a hc X u) K μ (H/F)) :
    arcRestAt s k a hc f J X F σ u K μ ≤
      arcLoss X H * remainderCost s k a hc f J X F σ u := by
  by_cases e : u ∈ leftKeys s k X (f*F) σ
  · rw [arcRestAt,ite_eq_left e]
    refine arc_multiples xp fp (NeZero.pos f) hp (remainderCost_nonneg fp) ?_
    intro i _
    exact r.arc22 (by linarith) (by linarith) (Nat.dvd_mul_right f (i+1)) e (h e)
  · simp [arcRestAt,remainderCost,e]

/- Sum the individual nonnegative fourth integrals over all remaining layers,
    primitive conductors and all their eligible multiples for one box and F. -/
set_option maxRecDepth 4000 in
theorem BoxSelection.arc_rest {C : ℝ} (b : BoxSelection s k a hc X F B δ θ ν σ A C)
    (xp : 1 < X) (fp : 1 ≤ F) (hp : 0 ≤ H)
    (h : ∀ {f : ℕ} [NeZero f], f ≤ maxSource X F → ∀ u ∈ leftKeys s k X (f*F) σ,
      ArcKernel (sampleLayer f (windowHeight X F B) s k a hc X u) K μ (H/F)) :
    arcRestTotal s k a hc X F B σ K μ ≤
      arcLoss X H * (log X ^ C * X^(-(ν+θ)/2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b.total (arcLoss_nonneg xp hp))
  rw [arcRestTotal,energyCost,mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [mul_sum]
  have m : n+1 ≤ maxSource X F := mem_range.mp hn
  have r := b.sources (from_window xp fp m)
  exact sum_le_sum fun i _ => r.arc_multiples_bound xp fp hp (h m i)

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
variable {u v du dv : ℝ → ℂ} {A B : ℝ}

/-! ### ArcFourthLeibniz -/

lemma Weight.arcStar (p : Weight u du) : Weight (fun t => conj (u t)) (fun t => conj (du t)) :=
  ⟨fun t ht => (p.slope t ht).star,p.cont.star⟩

def Smooth3.arcStar (p : Smooth3 u A) : Smooth3 (fun t => conj (u t)) A where
  d t := conj (p.d t)
  b t := conj (p.b t)
  c t := conj (p.c t)
  w := p.w.arcStar
  w₁ := p.w₁.arcStar
  w₂ := p.w₂.arcStar
  z := ⟨by simp only [p.z.left,map_zero],by simp [p.z.right]⟩
  z₁ := ⟨by simp only [p.z₁.left,map_zero],by simp [p.z₁.right]⟩
  bounds t ht := by simp only [Complex.norm_conj]; exact p.bounds _ ht

lemma Weight.arcAdd (p : Weight u du) (r : Weight v dv) :
    Weight (fun t => u t + v t) (fun t => du t + dv t) :=
  ⟨fun t ht => (p.slope t ht).add (r.slope t ht),p.cont.add r.cont⟩

lemma Weight.arcMul (p : Weight u du) (r : Weight v dv) :
    Weight (fun t => u t * v t) (fun t => du t * v t + u t * dv t) :=
  ⟨fun t ht => (p.slope t ht).mul (r.slope t ht),
    (p.cont.mul r.continuous).add (p.continuous.mul r.cont)⟩

lemma arc_mul_bound {a b : ℂ} (h : ‖a‖ ≤ A) (g : ‖b‖ ≤ B) : ‖a*b‖ ≤ A*B :=
  (norm_mul _ _).trans_le (mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans h))

lemma arc_add_bound {a b : ℂ} (h : ‖a‖ ≤ A) (g : ‖b‖ ≤ A) : ‖a+b‖ ≤ 2*A :=
  (norm_add_le _ _).trans ((add_le_add h g).trans_eq (two_mul _).symm)

/-- A third derivative is admitted here in exchange for the existing Mellin
    estimate. The numerical factor 8 is the largest Leibniz row sum. -/
def Smooth3.arcMul (p : Smooth3 u A) (r : Smooth3 v B) :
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
open scoped Classical ComplexConjugate Pointwise ContDiff
open LixiangAnalyticNumberTheory.DirichletLFunctions

/-! ### ArcFourthMellin -/

variable {f q : ℕ} {W : Finset (Sample f)} {K : ℤ → ℝ → ℂ}
  {c : Sample f → ℂ} {μ : Measure ℝ} {D H : ℝ}

open Real LixiangAnalyticNumberTheory.SieveMethods

def arcRemod (P : ℤ → ℝ → ℂ) (j : ℤ) (t : ℝ) := P j t * tone j 0 t

lemma arc_pair_phase (P : ℤ → ℝ → ℂ) (x : ArcPairIndex f) (t : ℝ) :
    arcKPair (arcRemod P) x t = arcKPair P x t * tone (arcPair x).2 0 t := by
  simp only [arcKPair,arcRemod,arcPair,Prod.snd_add,tone_eq,zero_mul,sub_zero,Int.cast_add,
    mul_add,e_add]
  ring

lemma arc_cross_phase (P : ℤ → ℝ → ℂ) (x y : ArcPairIndex f) (t : ℝ) :
    arcCross (arcRemod P) x y t = arcCross P x y t * tone (arcDelta x y) 0 t := by
  simp only [arcCross,arc_pair_phase,tone_eq,arcDelta,Int.cast_sub,zero_mul,sub_zero,mul_sub,map_mul]
  rw [sub_eq_add_neg,e_add,e_neg,Complex.star_def]
  ring

def arcMeasure : Measure ℝ := volume.restrict (Set.Ioc (1/2:ℝ) 4)

lemma arc_cross_integral (P : ℤ → ℝ → ℂ) (x y : ArcPairIndex f) :
    (∫ t, arcCross (arcRemod P) x y t ∂arcMeasure) =
      oscIntegral (arcCross P x y) (arcDelta x y) 0 := by
  simp only [arcMeasure,arc_cross_phase,oscIntegral,intervalIntegral.integral_of_le
    (by norm_num : (1/2:ℝ) ≤ 4)]

def arcMellinCost (D : ℝ) := 262144 * (8*(8*D*D)*(8*D*D))

theorem arc_mellin {P : ℤ → ℝ → ℂ}
    (p : ∀ z ∈ W, Smooth3 (P z.2) D) :
    ArcKernel W (arcRemod P) arcMeasure (arcMellinCost D) := by
  have pair (x : ArcPairIndex f) (hx : x ∈ W ×ˢ W) :
      Nonempty (Smooth3 (arcKPair P x) (8*D*D)) :=
    ⟨(p x.1 (mem_product.mp hx).1).arcMul (p x.2 (mem_product.mp hx).2)⟩
  have cross (x : ArcPairIndex f) (hx : x ∈ W ×ˢ W)
      (y : ArcPairIndex f) (hy : y ∈ W ×ˢ W) :
      Nonempty (Smooth3 (arcCross P x y) (8*(8*D*D)*(8*D*D))) :=
    ⟨(pair x hx).some.arcMul (pair y hy).some.arcStar⟩
  refine ⟨?_,?_,?_⟩
  · unfold arcMellinCost
    rw [mul_assoc 8,← sq]
    positivity
  · intro x hx y hy
    have c := (cross x hx y hy).some
    have t := (c.w.integrable (arcDelta x y) 0).1
    change Integrable (fun a => arcCross (arcRemod P) x y a) arcMeasure
    simp_rw [arc_cross_phase]
    exact t
  · intro x hx y hy
    rw [arc_cross_integral,mul_one_div]
    exact (cross x hx y hy).some.zero_decay _

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Real

/-! ### ArcFourthRestrict -/

variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}

variable {V : ℤ → ℝ → ℂ} {R T : Set ℝ}

def arcResponseB (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (f q : ℕ) [NeZero f] [NeZero q] (J : ℕ) (X : ℝ)
    (u : Indices s) (K : ℤ → ℝ → ℂ) (t : ℝ) :=
  ∑ x : ZMod q, ‖arcResponse q (sampleLayer f J s k a hc X u) (boxCoeff s k a c X) K x t‖^4

lemma arc_layer_mono [NeZero q] [NeZero f]
    (r : R ⊆ T) (v : T ⊆ compactRange)
    (ck : ∀ j : ℤ, ContinuousOn (V j) compactRange)
    (e : ∀ j : ℤ, Set.EqOn (K j) (V j) R) (m : MeasurableSet R) :
    arcLayerIntegral s k a hc f q J X u K (volume.restrict R) ≤
      arcLayerIntegral s k a hc f q J X u V (volume.restrict T) := by
  let Z := fun k' => arcResponseB s k a hc f q J X u k'
  have cv : ContinuousOn (Z V) compactRange := by
    refine continuousOn_finsetSum _ fun b _ => ContinuousOn.pow (ContinuousOn.norm ?_) _
    exact continuousOn_finsetSum _ fun z _ => continuousOn_const.mul (ck z.2)
  have pos : ∀ t, 0 ≤ Z V t := fun _ => sum_nonneg (fun _ _ => by positivity)
  have eq : Set.EqOn (Z K) (Z V) R := by
    intro t ht
    unfold Z arcResponseB arcResponse
    simp only [fun j => e j ht]
  exact (setIntegral_congr_fun m eq).trans_le
    (setIntegral_mono_set (cv.integrableOn_Icc.mono_set v) (Filter.Eventually.of_forall pos)
      (Filter.Eventually.of_forall (fun _ h => r h)))

theorem arc_total_mono (r : R ⊆ T) (v : T ⊆ compactRange)
    (ck : ∀ j : ℤ, ContinuousOn (V j) compactRange)
    (e : ∀ j : ℤ, Set.EqOn (K j) (V j) R) (m : MeasurableSet R) :
    arcRestTotal s k a hc X F B σ K (volume.restrict R) ≤
      arcRestTotal s k a hc X F B σ V (volume.restrict T) := by
  refine sum_le_sum fun n _ => sum_le_sum fun i _ => ?_
  unfold arcRestAt
  split
  · exact sum_le_sum fun _ _ => arc_layer_mono r v ck e m
  · exact le_rfl

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Real

/-! ### ArcFourthSegment -/

variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}

variable {P : ℤ → ℝ → ℂ} {D C : ℝ}

lemma arc_mellin_rescale (D : ℝ) (fp : 0 < F) :
    arcMellinCost (D/√F) = arcMellinCost D/F/F := by
  have p := sqrt_pos.mpr fp
  unfold arcMellinCost
  field_simp
  ring_nf
  rw [show (√F)^4 = F^2 by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt fp.le]]

lemma arc_loss_rescale (X D T : ℝ) (fp : 0 < F) :
    F * (arcLoss X (D/F) * T) = arcLoss X D * T := by
  unfold arcLoss
  field_simp

theorem BoxSelection.arc_segment (b : BoxSelection s k a hc X F B δ θ ν σ A C)
    (xp : 1 < X) (fp : 1 ≤ F)
    (p : ∀ j : ℤ, Smooth3 (P j) (D/√F))
    (u : ∀ j : ℤ, Set.EqOn (K j) (arcRemod P j) (Set.Icc 1 2)) :
    F * arcRestTotal s k a hc X F B σ K (volume.restrict (Set.Icc 1 2)) ≤
      arcLoss X (arcMellinCost D) * (log X ^ C * X^(-(ν+θ)/2)) := by
  have f₁ : 0 < F := by linarith
  have sub : Set.Icc (1:ℝ) 2 ⊆ Set.Ioc (1/2:ℝ) 4 := by
    intro t h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have cont (j : ℤ) : ContinuousOn (arcRemod P j) compactRange :=
    (p j).w.continuous.mul ((tone_continuous _ _).mono fun _ h => range_pos h)
  have hp : 0 ≤ arcMellinCost D/F := by
    unfold arcMellinCost
    rw [mul_assoc 8,← sq]
    positivity
  rw [← arc_loss_rescale _ _ _ f₁]
  refine mul_le_mul_of_nonneg_left ?_ f₁.le
  refine (arc_total_mono sub Set.Ioc_subset_Icc_self cont u measurableSet_Icc).trans ?_
  apply b.arc_rest xp fp hp
  intro f inst _ i _
  rw [← arc_mellin_rescale _ f₁]
  exact arc_mellin fun z _ => p z.2

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

/-! ### GaussExpansion -/

lemma unit_character_kernel (x y : ZMod q) (hy : IsUnit y) :
    (∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ y) =
      if x = y then (q.totient : ℂ) else 0 := by
  by_cases h : IsUnit x
  · have u : Ring.inverse x = x⁻¹ := by
      obtain ⟨w,rfl⟩ := h
      rw [Ring.inverse_unit,ZMod.inv_coe_unit]
    simp only [MulChar.inv_apply,u]
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ h y
  · rw [ite_eq_right (show x ≠ y from fun e => h (e.symm ▸ hy))]
    exact sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit _ h,zero_mul]

theorem gauss_inversion_unit {y : ZMod q} (hy : IsUnit y) :
    (∑ χ : DirichletCharacter ℂ q, shiftedGaussSum χ⁻¹ 1 * χ y) =
      (q.totient:ℂ) * ZMod.stdAddChar y := by
  simp only [gaussSum_one_eq_mathlib,gaussSum,sum_mul]
  rw [sum_comm]
  have z (x : ZMod q) :
      (∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * ZMod.stdAddChar x * χ y) =
        if x = y then (q.totient:ℂ) * ZMod.stdAddChar x else 0 := by
    simp_rw [mul_right_comm _ (ZMod.stdAddChar x),← sum_mul,unit_character_kernel x y hy]
    split <;> simp
  simp_rw [z]
  simp

lemma stdAddChar_mul_nat (q a n : ℕ) [NeZero q] :
    ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)) = e ((a:ℝ)*n/q) := by
  have h := ZMod.stdAddChar_coe (N:=q) ((a:ℤ)*n)
  unfold e
  push_cast at h ⊢
  rw [h]
  congr 1
  ring

def arcValue (q a n : ℕ) [NeZero q] :=
  ∑ s ∈ arcSources q, arcFactor q a s * originValue s n

theorem arcValue_unit (ha : a.Coprime q) (hn : n.Coprime q) :
    arcValue q a n = e ((a:ℝ)*n/q) := by
  let g := fun χ : DirichletCharacter ℂ q =>
    shiftedGaussSum χ⁻¹ 1 * χ ((a:ZMod q)*n)
  have h : IsUnit ((a:ZMod q)*n) :=
    ((ZMod.isUnit_iff_coprime a q).mpr ha).mul ((ZMod.isUnit_iff_coprime n q).mpr hn)
  have k : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  calc
    _ = (∑ s ∈ arcSources q, g (arcChar q s)) / (q.totient:ℂ) := by
      rw [sum_div]
      refine sum_congr rfl fun s hs => ?_
      have o : arcChar q s n = originValue s n := by
        have d := (arcSources_mem.mp hs).1
        rw [arcChar_eq d,raised_nat s d hn]
      rw [arcFactor,← o]
      unfold g
      rw [map_mul]
      ring
    _ = _ := by
      rw [sum_arcSources]
      unfold g
      rw [gauss_inversion_unit h,stdAddChar_mul_nat,mul_div_cancel_left₀ _ k]

theorem arcValue_bound (q a n : ℕ) [NeZero q] :
    ‖arcValue q a n‖ ≤ √(q:ℝ) := by
  have p : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  calc
    _ ≤ ∑ _s ∈ arcSources q, √(q:ℝ) / (q.totient:ℝ) := by
      apply norm_sum_le_of_le
      intro s hs
      rw [norm_mul]
      have d := Nat.le_of_dvd (NeZero.pos q) (arcSources_mem.mp hs).1
      exact (mul_le_of_le_one_right (norm_nonneg _) (s.2.norm_le_one _)).trans
        ((arcFactor_bound hs a).trans (div_le_div_of_nonneg_right
          (sqrt_le_sqrt (Nat.cast_le.mpr d)) p.le))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_arcSources,mul_div_cancel₀ _ p.ne']

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {N : ℕ}

/-! ### GaussNonunit -/

lemma bad_prime_power_dvd (u : n ≤ N) (h : ¬ n.Coprime q)
    (p : ArithmeticFunction.vonMangoldt n ≠ 0) :
    n ∈ (q^(Nat.log 2 N)).divisors := by
  obtain ⟨r,k,rp,_,rfl⟩ := (isPrimePow_nat_iff n).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp p)
  have d : r ∣ q := rp.dvd_iff_not_coprime.mpr (fun c => h (c.pow_left k))
  have t : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left rp.two_le k).trans u)
  exact Nat.mem_divisors.mpr
    ⟨(pow_dvd_pow_of_dvd d k).trans (pow_dvd_pow q t),pow_ne_zero _ (NeZero.ne q)⟩

/-- Only prime-power indices contribute. All bad ones divide one common
    integer, so the exact divisor sum of Λ bounds their total weight. -/
theorem nonunit_mass (q N : ℕ) [NeZero q] :
    (∑ n ∈ Icc 1 N with ¬ n.Coprime q, ArithmeticFunction.vonMangoldt n) ≤
      (Nat.log 2 N:ℝ) * log q := by
  let S := (Icc 1 N).filter fun n => ¬ n.Coprime q
  let T := S.filter fun n => ArithmeticFunction.vonMangoldt n ≠ 0
  have sub : T ⊆ (q^(Nat.log 2 N)).divisors := by
    intro n hn
    obtain ⟨m,p⟩ := mem_filter.mp hn
    obtain ⟨u,h⟩ := mem_filter.mp m
    exact bad_prime_power_dvd (mem_Icc.mp u).2 h p
  calc
    _ = ∑ n ∈ T, ArithmeticFunction.vonMangoldt n :=
      (sum_filter_of_ne (s:=S) (fun _ _ nz => nz)).symm
    _ ≤ ∑ n ∈ (q^(Nat.log 2 N)).divisors, ArithmeticFunction.vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = _ := by rw [ArithmeticFunction.vonMangoldt_sum,Nat.cast_pow,log_pow]

lemma log2_bound {X : ℝ} (xp : 1 ≤ X) :
    (Nat.log 2 ⌊3*X⌋₊:ℝ) ≤ 4*(1+log X) := by
  have p : 0 < X := by linarith
  have y : ⌊3*X⌋₊ ≠ 0 := Nat.ne_of_gt ((Nat.one_le_floor_iff _).mpr (by linarith))
  have h : (2:ℝ)^Nat.log 2 ⌊3*X⌋₊ ≤ 3*X := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast Nat.pow_log_le_self 2 y
  have l := log_le_log (by positivity) h
  rw [log_pow,log_mul (by norm_num) p.ne'] at l
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),log_two_gt_d9,log_nonneg xp,
    Nat.cast_nonneg (α:=ℝ) (Nat.log 2 ⌊3*X⌋₊)]

theorem gauss_nonunit_error (ha : a.Coprime q) (N : ℕ) (w : ℕ → ℂ)
    (u : ∀ n ∈ Icc 1 N, ‖w n‖ ≤ 1) :
    ‖(∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n:ℂ) *
        (e ((a:ℝ)*n/q) * w n)) -
      ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n:ℂ) * (arcValue q a n * w n)‖ ≤
      ((Nat.log 2 N:ℝ)*log q) * (1+√(q:ℝ)) := by
  rw [← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (nonunit_mass q N) (by positivity))
  rw [sum_filter,sum_mul]
  apply norm_sum_le_of_le
  intro n hn
  by_cases h : n.Coprime q
  · rw [arcValue_unit ha h,sub_self,norm_zero,ite_eq_right (not_not.mpr h),zero_mul]
  rw [ite_eq_left h,← mul_sub,← sub_mul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
  refine (mul_le_of_le_one_right (norm_nonneg _) (u n hn)).trans ?_
  exact (norm_sub_le _ _).trans (add_le_add (norm_e _).le (arcValue_bound q a n))

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {w : ℝ → ℂ} {X η x ξ : ℝ}

/-! ### GaussSeries -/

def smoothMangoldt (w : ℝ → ℂ) (X x : ℝ) :=
  (∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
    (w (n/X) * e ((n:ℝ)*x))) / (X:ℂ)

def arcModel (q a : ℕ) [NeZero q] (w : ℝ → ℂ) (X ξ : ℝ) :=
  (∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
    (arcValue q a n * oscillatingTest w ξ (n/X))) / (X:ℂ)

def arcMode (q a : ℕ) [NeZero q] (hw : ContDiff ℝ ∞ w) (X η ξ : ℝ) (j : ℤ) :=
  ∑ s ∈ arcSources q, arcFactor q a s *
    combinedMode s.2 (oscillatingTest_smooth hw ξ) X η standardCutoff j

theorem arcMode_sum (x : 0 < X) (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (q a : ℕ) [NeZero q] (ξ : ℝ) :
    HasSum (arcMode q a hw X η ξ) (arcModel q a w X ξ) := by
  have h := hasSum_sum (s:=arcSources q)
    (f:=fun s j => arcFactor q a s *
      combinedMode s.2 (oscillatingTest_smooth hw ξ) X η standardCutoff j)
    (a:=fun s => arcFactor q a s *
      ((∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
        (originValue s n * oscillatingTest w ξ (n/X))) / (X:ℂ)))
    (fun s _ => (oscillatingSeries hw v x s.2 ξ).mul_left _)
  have e : (∑ s ∈ arcSources q, arcFactor q a s *
      ((∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
        (originValue s n * oscillatingTest w ξ (n/X))) / (X:ℂ))) = arcModel q a w X ξ := by
    simp only [← mul_div_assoc,← sum_div,mul_sum,arcModel]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [arcValue,sum_mul,mul_sum]
    apply sum_congr rfl
    intro s _
    ring
  rw [e] at h
  exact h

omit [NeZero q] in
lemma gauss_phase_split (n : ℕ) (k : ℤ)
    (hx : x = (a:ℝ)/q + ξ/X + k) :
    e ((n:ℝ)*x) = e ((a:ℝ)*n/q) * e (ξ*(n/X)) := by
  have u : (n:ℝ)*x = (a:ℝ)*n/q + ξ*(n/X) + ((n:ℤ)*k:ℤ) := by
    rw [hx]
    push_cast
    ring
  rw [u,e_add_int,e_add]

lemma arcModel_error (ha : a.Coprime q) (xp : 0 < X)
    (hw : ∀ r, ‖w r‖ ≤ 1) (k : ℤ) (hx : x = (a:ℝ)/q + ξ/X + k) :
    ‖smoothMangoldt w X x - arcModel q a w X ξ‖ ≤
      ((Nat.log 2 ⌊3*X⌋₊:ℝ)*log q)*(1+√(q:ℝ))/X := by
  have b (n : ℕ) (_ : n ∈ Icc 1 ⌊3*X⌋₊) :
      ‖oscillatingTest w ξ (n/X)‖ ≤ 1 := by
    rw [oscillatingTest,norm_mul,norm_e,mul_one]
    exact hw _
  have h := gauss_nonunit_error ha ⌊3*X⌋₊ _ b
  have u (n : ℕ) : w (n/X) * e ((n:ℝ)*x) =
      e ((a:ℝ)*n/q) * oscillatingTest w ξ (n/X) := by
    rw [gauss_phase_split n k hx,oscillatingTest]
    ring
  rw [smoothMangoldt,arcModel,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp]
  simp only [u]
  exact div_le_div_of_nonneg_right h xp.le

lemma gauss_error_budget (xp : 1 ≤ X) (hq : (q:ℝ) ≤ √X) :
    ((Nat.log 2 ⌊3*X⌋₊:ℝ)*log q)*(1+√(q:ℝ))/X ≤
      8*(1+log X)^2 * X^(-3/4:ℝ) := by
  have p : 0 < X := by linarith
  have l := log_nonneg xp
  have qp : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have qx : (q:ℝ) ≤ X := hq.trans (by nlinarith [sq_sqrt p.le,sqrt_nonneg X])
  have a := (log_le_log qp qx).trans (by linarith : log X ≤ 1+log X)
  have b : 1 + √(q:ℝ) ≤ 2 * X^(1/4:ℝ) := by
    have h : √(√X) = X^(1/4:ℝ) := by
      rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul p.le]
      norm_num
    have u := (sqrt_le_sqrt hq).trans_eq h
    linarith [one_le_rpow xp (by norm_num : (0:ℝ) ≤ 1/4)]
  have h : X^(-3/4:ℝ) = X^(1/4:ℝ) / X := by
    rw [show (-3:ℝ)/4 = 1/4 - 1 by norm_num,rpow_sub p,rpow_one]
  rw [h]
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul (log2_bound xp) a (log_natCast_nonneg _) (by positivity))
    b (by positivity) (by positivity)) p.le).trans_eq ?_
  ring

/-- Unit and nonunit terms are separated on Λ itself, before the
    convolution expansion. Uniform in the offset and the window. -/
theorem gauss_expansion (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (h : ∀ r, ‖w r‖ ≤ 1) (xp : 1 ≤ X) (hq : (q:ℝ) ≤ √X) (ha : a.Coprime q)
    (k : ℤ) (hx : x = (a:ℝ)/q + ξ/X + k) :
    HasSum (arcMode q a hw X η ξ) (arcModel q a w X ξ) ∧
    ‖smoothMangoldt w X x - arcModel q a w X ξ‖ ≤ 8*(1+log X)^2 * X^(-3/4:ℝ) := by
  have p : 0 < X := by linarith
  exact ⟨arcMode_sum p hw v q a ξ,
    (arcModel_error ha p h k hx).trans (gauss_error_budget xp hq)⟩

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X η : ℝ}

/-! ### GaussSmoothing -/

/-- This inner cutoff changes the sharp sum only on two short intervals.
    It is a difference of translates at the same scale. -/
def primeWindow (η t : ℝ) : ℝ :=
  smoothTransition ((t-η)/η) - smoothTransition ((t-(2-η))/η)

def primeCutoff (η t : ℝ) := (primeWindow η t : ℂ)

theorem primeCutoff_smooth (η : ℝ) : ContDiff ℝ ∞ (primeCutoff η) := by
  have p : ContDiff ℝ ∞ (primeWindow η) := by unfold primeWindow; fun_prop
  exact contDiff_iff_contDiffAt.mpr fun _ => complex_lift p.contDiffAt

lemma primeWindow_unit (hp : 0 < η) (hu : η ≤ 1) (t : ℝ) :
    0 ≤ primeWindow η t ∧ primeWindow η t ≤ 1 := by
  unfold primeWindow
  refine ⟨sub_nonneg.mpr (smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hp.le)),?_⟩
  exact (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)

theorem primeCutoff_bounds (hp : 0 < η) (hu : η ≤ 1) (t : ℝ) :
    ‖primeCutoff η t‖ ≤ 1 ∧ ‖1-primeCutoff η t‖ ≤ 1 := by
  obtain ⟨a,b⟩ := primeWindow_unit hp hu t
  rw [primeCutoff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr b)]
  exact ⟨b,sub_le_self _ a⟩

theorem primeCutoff_support (hp : 0 < η) (hu : η ≤ 1)
    {t : ℝ} (nz : primeCutoff η t ≠ 0) : η < t ∧ t < 2 := by
  unfold primeCutoff primeWindow at nz
  constructor
  · by_contra! b
    have e : (t-η)/η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    have h : (t-(2-η))/η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    simp [smoothTransition.zero_of_nonpos e,smoothTransition.zero_of_nonpos h] at nz
  · by_contra! b
    have e : 1 ≤ (t-η)/η := (le_div_iff₀ hp).mpr (by linarith)
    have h : 1 ≤ (t-(2-η))/η := (le_div_iff₀ hp).mpr (by linarith)
    simp [smoothTransition.one_of_one_le e,smoothTransition.one_of_one_le h] at nz

theorem primeCutoff_window (hp : 0 < η) (hu : η ≤ 1) :
    RealWindow η (primeCutoff η) := by
  intro t nz
  obtain ⟨a,b⟩ := primeCutoff_support hp hu nz
  exact ⟨a.le,by linarith⟩

theorem primeCutoff_one (hp : 0 < η) {t : ℝ} (l : 2*η ≤ t) (u : t ≤ 2-η) :
    primeCutoff η t = 1 := by
  have a : 1 ≤ (t-η)/η := (le_div_iff₀ hp).mpr (by linarith)
  have b : (t-(2-η))/η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  simp [primeCutoff,primeWindow,smoothTransition.one_of_one_le a,smoothTransition.zero_of_nonpos b]

lemma primeCutoff_sum (hp : 0 < η) (hu : η ≤ 1) (xp : 1 ≤ X) (x : ℝ) :
    smoothMangoldt (primeCutoff η) X x =
    (∑ n ∈ Icc 1 ⌊2*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
      (primeCutoff η (n/X) * e ((n:ℝ)*x))) / (X:ℂ) := by
  have p : 0 < X := by linarith
  unfold smoothMangoldt
  congr 1
  symm
  refine sum_subset (Icc_subset_Icc_right (Nat.floor_mono (by linarith : 2*X ≤ 3*X))) ?_
  intro n hn ne
  have h : primeCutoff η (n/X) = 0 := by
    by_contra nz
    have u := (div_lt_iff₀ p).mp (primeCutoff_support hp hu nz).2
    exact ne (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_floor u.le⟩)
  rw [h,zero_mul,mul_zero]

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

/-! ### GaussDerivatives -/

open scoped Topology

def primeStep (x : ℝ) := (smoothTransition x : ℂ)

lemma primeStep_smooth : ContDiff ℝ ∞ primeStep :=
  contDiff_iff_contDiffAt.mpr fun _ => complex_lift smoothTransition.contDiffAt

lemma primeStep_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖iteratedDeriv n primeStep x‖ ≤ C := by
  have h := primeStep_smooth.continuous_iteratedDeriv n (by simp)
  obtain ⟨D,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn h.continuousOn
  have tp : 0 < max D 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max D 1,tp,fun x => ?_⟩
  by_cases m : x ∈ Set.Icc (0:ℝ) 1
  · exact (b x m).trans (le_max_left _ _)
  have w : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ primeStep =ᶠ[𝓝 x] fun _ => c := by
    simp only [Set.mem_Icc,not_and_or,not_le] at m
    rcases m with m|m
    · refine ⟨0,by simp,?_⟩
      filter_upwards [gt_mem_nhds m] with y hy
      simp [primeStep,smoothTransition.zero_of_nonpos hy.le]
    · refine ⟨1,by simp,?_⟩
      filter_upwards [lt_mem_nhds m] with y hy
      simp [primeStep,smoothTransition.one_of_one_le hy.le]
  obtain ⟨c,hc,wc⟩ := w
  rw [wc.iteratedDeriv_eq n]
  cases n with
  | zero => simpa using hc.trans (le_max_right D 1)
  | succ n =>
    have t : iteratedDeriv n (fun _ : ℝ => (0:ℂ)) = fun _ => 0 := by
      clear h b
      induction n with
      | zero => simp
      | succ n ih => rw [iteratedDeriv_succ,ih]; ext; simp
    rw [iteratedDeriv_succ']
    have v : deriv (fun _ : ℝ => c) = fun _ => 0 := by ext; simp
    rw [v,t,norm_zero]
    exact tp.le

def shiftedStep (η t x : ℝ) := primeStep (η⁻¹ * (x - t))

lemma shiftedStep_smooth (η t : ℝ) (n : ℕ) :
    ContDiff ℝ n (shiftedStep η t) := by
  exact (primeStep_smooth.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).comp
    (by fun_prop : ContDiff ℝ n (fun x => η⁻¹*(x-t)))

lemma shiftedStep_bound {η C : ℝ} (hp : 0 < η) (n : ℕ)
    (b : ∀ t, ‖iteratedDeriv n primeStep t‖ ≤ C) (t x : ℝ) :
    ‖iteratedDeriv n (shiftedStep η t) x‖ ≤ C/η^n := by
  have h : ContDiff ℝ n primeStep := primeStep_smooth.of_le (by simp)
  have z := iteratedDeriv_comp_sub_const n (fun x => primeStep (η⁻¹*x)) t
  rw [iteratedDeriv_comp_const_smul h] at z
  unfold shiftedStep
  rw [z,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_pow,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (b _) (by positivity)

/-- Every fixed order of differentiation costs only the corresponding
    power of the reciprocal smoothing scale. -/
theorem primeCutoff_derivatives (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ η : ℝ, 0 < η → ∀ x, ‖iteratedDeriv n (primeCutoff η) x‖ ≤ D/η^n := by
  obtain ⟨C,p,b⟩ := primeStep_bound n
  refine ⟨C+C,by positivity,fun η hp x => ?_⟩
  have e : primeCutoff η = shiftedStep η η - shiftedStep η (2-η) := by
    funext y
    simp only [primeCutoff,primeWindow,Pi.sub_apply,shiftedStep,primeStep,div_eq_inv_mul,
      Complex.ofReal_sub]
  rw [e,iteratedDeriv_sub (shiftedStep_smooth η η n).contDiffAt
    (shiftedStep_smooth η (2-η) n).contDiffAt,add_div]
  exact (norm_sub_le _ _).trans (add_le_add (shiftedStep_bound hp n b _ _)
    (shiftedStep_bound hp n b _ _))

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X η : ℝ}

/-! ### GaussPrimeError -/

def cutoffEdge (X η : ℝ) :=
  (Icc 1 ⌊2*X⌋₊).filter fun n : ℕ => primeCutoff η (n/X) ≠ 1

lemma cutoffEdge_card (xp : 1 ≤ X) (hp : 0 < η) (hu : η ≤ 1) :
    ((cutoffEdge X η).card:ℝ) ≤ 3*η*X+1 := by
  have p : 0 < X := by linarith
  have u : 0 ≤ (2-η)*X := mul_nonneg (by linarith) p.le
  have low : ⌊(2-η)*X⌋₊ ≤ ⌊2*X⌋₊ := Nat.floor_mono
    (mul_le_mul_of_nonneg_right (by linarith) p.le)
  have sub : cutoffEdge X η ⊆ Ioc 0 ⌊2*η*X⌋₊ ∪ Ioc ⌊(2-η)*X⌋₊ ⌊2*X⌋₊ := by
    intro n hn
    obtain ⟨b,ne⟩ := mem_filter.mp hn
    obtain ⟨a,c⟩ := mem_Icc.mp b
    by_cases l : (n:ℝ) ≤ 2*η*X
    · exact mem_union_left _ (mem_Ioc.mpr ⟨a,Nat.le_floor l⟩)
    · by_cases h : (n:ℝ) ≤ (2-η)*X
      · exact False.elim (ne (primeCutoff_one hp
          ((le_div_iff₀ p).mpr (le_of_not_ge l)) ((div_le_iff₀ p).mpr h)))
      · exact mem_union_right _ (mem_Ioc.mpr ⟨(Nat.floor_lt u).mpr (lt_of_not_ge h),c⟩)
  refine (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le ..))).trans ?_
  rw [Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero,Nat.cast_add,Nat.cast_sub low]
  linarith [Nat.floor_le (by positivity : 0 ≤ 2*η*X),
    Nat.floor_le (by positivity : 0 ≤ 2*X),Nat.lt_floor_add_one ((2-η)*X)]

def cutoffLoss (X η : ℝ) (n : ℕ) := primeLine X n * (1-primeCutoff η (n/X))

theorem cutoff_difference (xp : 1 ≤ X) (hp : 0 < η) (hu : η ≤ 1) (x : ℝ) :
    primeWave X x - smoothMangoldt (primeCutoff η) X x =
      harmonicSum (cutoffEdge X η) (fun n : ℕ => (n:ℤ)) (cutoffLoss X η) x := by
  rw [primeWave_eq,primeCutoff_sum hp hu xp x,← sub_div,← sum_sub_distrib,sum_div,
    harmonicSum,cutoffEdge]
  rw [sum_filter_of_ne (fun n _ h => by
    intro e
    simp [cutoffLoss,e] at h)]
  refine sum_congr rfl fun n _ => ?_
  rw [cutoffLoss,primeLine,Int.cast_natCast]
  ring

lemma cutoffLoss_le (xp : 1 ≤ X) (hp : 0 < η) (hu : η ≤ 1)
    {n : ℕ} (hn : n ∈ cutoffEdge X η) :
    ‖cutoffLoss X η n‖ ≤ log (2*X)/X := by
  have p : 0 < X := by linarith
  obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hn).1
  rw [cutoffLoss,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (primeCutoff_bounds hp hu _).2).trans ?_
  rw [primeLine,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p]
  exact div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
    (log_le_log (by positivity) ((Nat.cast_le.mpr u).trans (Nat.floor_le (by positivity))))) p.le

theorem prime_smoothing_error (xp : 1 ≤ X) (hp : 0 < η) (hu : η ≤ 1) :
    X * (∫ x in (0:ℝ)..1, ‖primeWave X x - smoothMangoldt (primeCutoff η) X x‖^2)
      ≤ (3*η+1/X)*log (2*X)^2 := by
  have p : 0 < X := by linarith
  have h := harmonic_parseval (cutoffEdge X η)
    (freq:=fun n : ℕ => (n:ℤ)) Nat.cast_injective (cutoffLoss X η) 0
  rw [zero_add] at h
  simp_rw [cutoff_difference xp hp hu]
  rw [h]
  calc
    _ ≤ X * ∑ _n ∈ cutoffEdge X η, (log (2*X)/X)^2 := by
      apply mul_le_mul_of_nonneg_left _ p.le
      exact sum_le_sum fun _ hn =>
        pow_le_pow_left₀ (norm_nonneg _) (cutoffLoss_le xp hp hu hn) _
    _ ≤ X * ((3*η*X+1) * (log (2*X)/X)^2) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cutoffEdge_card xp hp hu)
        (sq_nonneg _)) p.le
    _ = _ := by field_simp

theorem prime_arc_point (xp : 1 ≤ X) (hp : 0 < η) (hu : η ≤ 1)
    (x : ℝ) (ha : a.Coprime q) (hq : (q:ℝ) ≤ √X) :
    HasSum (arcMode q a (primeCutoff_smooth η) X η (X*(x-(a:ℝ)/q)))
      (arcModel q a (primeCutoff η) X (X*(x-(a:ℝ)/q))) ∧
    ‖smoothMangoldt (primeCutoff η) X x -
      arcModel q a (primeCutoff η) X (X*(x-(a:ℝ)/q))‖ ≤
        8*(1+log X)^2 * X^(-3/4:ℝ) := by
  have p : 0 < X := by linarith
  refine gauss_expansion (ξ:=X*(x-(a:ℝ)/q)) (primeCutoff_smooth η)
    (primeCutoff_window hp hu) (fun t => (primeCutoff_bounds hp hu t).1) xp hq ha 0 ?_
  rw [mul_div_cancel_left₀ _ p.ne',Int.cast_zero]
  ring

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X F B : ℝ}

/-! ### GaussWindow -/

/-- The input z and the coefficient b z are common to all denominators.
    Only primitive sources whose conductor divides q contribute. -/
def arcWindow (q a : ℕ) [NeZero q] (W : Finset SourcePoint)
    (b : SourcePoint → ℂ) (K : ℤ → ℝ → ℂ) (ξ : ℝ) :=
  ∑ z ∈ W with z.1.1 ∣ q, arcFactor q a z.1 * b z * K z.2 ξ

lemma arcWindow_filter (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) (B : ℝ) :
    ((fullWindow X F B).filter fun z => z.1.1 ∣ q) =
      arcSources q ×ˢ Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ) := by
  ext z
  rw [mem_filter,fullWindow,conductor_mem,mem_product,arcSources_mem,mem_Icc]
  constructor
  · rintro ⟨⟨_,p,h⟩,d⟩
    exact ⟨⟨d,p⟩,h⟩
  · rintro ⟨⟨d,p⟩,h⟩
    have u : q ≤ maxSource X F :=
      Nat.le_floor ((le_div_iff₀ (by linarith : 0 < F)).mpr big)
    exact ⟨⟨⟨Nat.pos_of_dvd_of_pos d (NeZero.pos q),
      (Nat.le_of_dvd (NeZero.pos q) d).trans u⟩,p,h⟩,d⟩

theorem arcWindow_eq (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) (a : ℕ)
    (b : SourcePoint → ℂ) (K : ℤ → ℝ → ℂ) (ξ : ℝ) :
    arcWindow q a (fullWindow X F B) b K ξ =
      ∑ s ∈ arcSources q, arcFactor q a s *
        ∑ j ∈ Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ), b (s,j) * K j ξ := by
  rw [arcWindow,arcWindow_filter fp big,sum_product]
  simp only [mul_sum,mul_assoc]

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter

/-! ### LogTransport -/

/-- The Jacobian belongs in the density. This transports y to v = exp(32 y). -/
def onPositive (g : ℝ → ℂ) (v : ℝ) :=
  if 0 < v then g (log v / 32) / (32*(v:ℂ)) else 0

variable {g : ℝ → ℂ}

def halfPeriod (g : ℝ → ℂ) : Prop := ∀ y, 1/2 ≤ |y| → g y = 0

lemma positive_off (u : halfPeriod g) {v : ℝ} (h : v ≤ exp (-16) ∨ exp 16 ≤ v) :
    onPositive g v = 0 := by
  unfold onPositive
  split
  · rename_i p
    have a : 1/2 ≤ |log v / 32| := by
      rcases h with l|r
      · exact le_trans (by linarith [(log_le_iff_le_exp p).mpr l]) (neg_le_abs _)
      · exact le_trans (by linarith [(le_log_iff_exp_le p).mpr r]) (le_abs_self _)
    rw [u _ a,zero_div]
  · rfl

lemma positive_compact (u : halfPeriod g) : HasCompactSupport (onPositive g) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=exp (-16)) (b:=exp 16))
  intro v hv
  apply positive_off u
  simp only [Set.mem_Icc,not_and_or,not_le] at hv
  exact hv.imp le_of_lt le_of_lt

lemma positive_smooth (u : halfPeriod g) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (onPositive g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases p : 0 < v
  · have h : ContDiffAt ℝ ∞ (fun t : ℝ => g (log t/32) / (32*(t:ℂ))) v := by
      have a : ContDiffAt ℝ ∞ (fun t : ℝ => g (log t/32)) v :=
        hg.contDiffAt.comp v ((contDiffAt_log.mpr p.ne').div_const 32)
      have b : ContDiffAt ℝ ∞ (fun t : ℝ => ((1/(32*t):ℝ):ℂ)) v :=
        complex_lift (contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (by positivity))
      have h := a.mul b
      simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
      simpa only [div_eq_mul_inv,one_mul] using h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds p] with t ht
    exact ite_eq_left ht
  · refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ((not_lt.mp p).trans_lt (exp_pos (-16)))] with t ht
    exact positive_off u (Or.inl (le_of_lt ht))

def transportMap (hg : ContDiff ℝ ∞ g) (u : halfPeriod g) : 𝓢(ℝ, ℂ) :=
  (positive_compact u).toSchwartzMap (positive_smooth u hg)

lemma onPositive_exp (g : ℝ → ℂ) (y : ℝ) :
    onPositive g (exp (32*y)) = g y / (32*(exp (32*y):ℂ)) := by
  rw [onPositive,ite_eq_left (exp_pos _),log_exp,mul_div_cancel_left₀ _ (by norm_num)]

lemma exp_subst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (off : ∀ v ≤ 0, f v = 0) :
    (∫ v : ℝ, f v) = ∫ y : ℝ, (32 * exp (32*y)) • f (exp (32*y)) := by
  have t : (Set.Ioi 0).indicator f = f := by
    ext v
    by_cases p : 0 < v
    · exact Set.indicator_of_mem p f
    · exact (Set.indicator_of_notMem p f).trans (off v (not_lt.mp p)).symm
  have h := integral_comp_exp f
  rw [← integral_indicator measurableSet_Ioi,t] at h
  rw [← h]
  simp_rw [mul_smul]
  rw [integral_smul,Measure.integral_comp_mul_left (fun z => exp z • f (exp z)),
    smul_smul,abs_of_pos (by norm_num : 0 < (32:ℝ)⁻¹),mul_inv_cancel₀ (by norm_num),one_smul]

end

end GoldbachReview
end
