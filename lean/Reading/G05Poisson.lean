import G03Layers
import Mathlib.Analysis.Fourier.PoissonSummation

/-! # 05　Poisson 求和

把长因子的四次矩转为对偶短和。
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

section
open Filter Asymptotics
variable {q : ℕ} [NeZero q] {p : Poly} {j : ℤ} {F : 𝓢(ℝ, ℂ)}

/-! ### PoissonGrid -/

/-- The Schwartz function is in coordinates y=n/q. The conductor is
    absorbed in F, so Poisson uses the integer lattice on every residue. -/
structure Grid (q : ℕ) (j : ℤ) (p : Poly) (F : 𝓢(ℝ, ℂ)) : Prop where
  neg : ∀ t : ℝ, t < 0 → F t = 0
  samples : ∀ n : ℕ, F ((n:ℝ)/q) =
    if n ∈ p.I then p.c n * e (log n / 32 * j) else 0

theorem Grid.residue (g : Grid q j p F) {a : ℕ} (ha : a < q) :
    (∑' k : ℤ, F ((a:ℝ)/q+k)) =
      ∑ n ∈ p.I with n % q = a, p.c n * e (log n/32*j) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let S := p.I.filter fun n => n % q = a
  let f (n : ℕ) : ℤ := ↑(n/q)
  have aux (n : ℕ) (hn : n ∈ S) : a + q*(n/q) = n := by
    rw [← (mem_filter.mp hn).2]; exact Nat.mod_add_div ..
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro n hn m hm eq
    have h : n/q = m/q := by exact_mod_cast (show ((n/q:ℕ):ℤ) = ↑(m/q:ℕ) from eq)
    exact (aux n hn).symm.trans ((congrArg (fun k => a+q*k) h).trans (aux m hm))
  rw [tsum_eq_sum (s := S.image f) ?_, sum_image inj]
  · refine sum_congr rfl fun n hn => ?_
    have t : (a:ℝ)+q*(↑(n/q:ℕ):ℝ) = n := by exact_mod_cast aux n hn
    have eq : (a:ℝ)/q + f n = (n:ℝ)/q := by
      unfold f
      rw [Int.cast_natCast]
      field_simp
      linarith
    rw [eq,g.samples,ite_eq_left (mem_filter.mp hn).1]
  · intro k hk
    rcases lt_or_ge k 0 with neg|nonneg
    · apply g.neg
      have ak : (a:ℝ) < q := by exact_mod_cast ha
      have tk : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [(div_lt_one qp).mpr ak]
    · let n := a + q*k.toNat
      have eq : (a:ℝ)/q + k = (n:ℝ)/q := by
        have h : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg nonneg
        unfold n
        push_cast
        rw [h]
        field_simp
      rw [eq, g.samples, ite_eq_right]
      intro hn
      apply hk
      have nmod : n % q = a := by simp [n, Nat.mod_eq_of_lt ha]
      have nd : n / q = k.toNat := by
        have l := Nat.mod_add_div n q
        rw [nmod] at l
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.add_left_cancel l)
      exact mem_image.mpr ⟨n, mem_filter.mpr ⟨hn,nmod⟩, by
        unfold f
        rw [nd, Int.toNat_of_nonneg nonneg]⟩

lemma fourier_sum (F : 𝓢(ℝ, ℂ)) : Summable fun n : ℤ => (𝓕 F) n :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (((𝓕 F).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

lemma unit_wave (x : ℝ) (n : ℤ) :
    fourier n (x : UnitAddCircle) = e (n*x) := by
  rw [fourier_coe_apply, e]
  push_cast
  congr 1
  ring

lemma wave_summable (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Summable fun n : ℤ => (𝓕 F) n * fourier n (x : UnitAddCircle) := by
  refine Summable.of_norm_bounded (fourier_sum F).norm fun i => ?_
  rw [norm_mul, unit_wave, norm_e, mul_one]

lemma gauss_fourier (χ : DirichletCharacter ℂ q) (l : ℤ) :
    (∑ a ∈ range q, χ a * fourier l (((a:ℝ)/q : ℝ) : UnitAddCircle)) =
      shiftedGaussSum χ (l : ZMod q) := by
  rw [gaussSum_int_eq_sum_range]
  refine sum_congr rfl fun a _ => ?_
  rw [fourier_coe_apply]
  push_cast
  congr 2
  ring

/-- Exact character Poisson formula before using primitivity. -/
theorem Grid.poisson (g : Grid q j p F) (z : Sample q) (hj : z.2 = j) :
    p.eval z = ∑' l : ℤ, shiftedGaussSum (ch z) (l : ZMod q) * (𝓕 F) l := by
  have qp : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have residue (a : ℕ) (ha : a ∈ range q) :
      (∑ n ∈ p.I with n%q = a, p.c n * phase q n z) =
      ch z a * ∑' l : ℤ, (𝓕 F) l * fourier l (((a:ℝ)/q : ℝ) : UnitAddCircle) := by
    rw [← F.tsum_eq_tsum_fourier, g.residue (mem_range.mp ha), mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have h : (a : ZMod q) = n := by
      rw [← (mem_filter.mp hn).2, ZMod.natCast_mod]
    rw [phase,wave,hj,h]
    ring
  have maps : ∀ n ∈ p.I, n%q ∈ range q := fun n _ => mem_range.mpr (Nat.mod_lt n qp)
  let g₁ (a : ℕ) (l : ℤ) := ch z a * ((𝓕 F) l * fourier l (((a:ℝ)/q : ℝ) : UnitAddCircle))
  have gs (a : ℕ) (_ : a ∈ range q) : Summable (g₁ a) :=
    (wave_summable F _).mul_left _
  unfold Poly.eval
  rw [← sum_fiberwise_of_maps_to (g := fun n => n%q) maps, sum_congr rfl residue]
  refine Eq.trans ?_ ((Summable.tsum_finsetSum gs).symm.trans ?_)
  · exact sum_congr rfl fun a _ => ((wave_summable F _).tsum_mul_left _).symm
  · refine tsum_congr fun l => ?_
    rw [← gauss_fourier, sum_mul]
    exact sum_congr rfl fun a _ => by unfold g₁; ring

end

section
open scoped ArithmeticFunction.zeta

/-! ### SmoothGrid -/

def smoothWeight (c : Cutoff) (k : ℕ) (x : ℝ) :=
  c.g (x/2^k) - c.g (2*x/2^k)

def amplitude (f : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  if f = ArithmeticFunction.log then log x else 1

def profile (q : ℕ) (c : Cutoff) (k : ℕ) (f : ArithmeticFunction ℝ) (j : ℤ) (t : ℝ) : ℂ :=
  ↑(smoothWeight c k (q*t) * amplitude f (q*t)) * e (log (q*t)/32*j)

variable {q : ℕ} [NeZero q] {c : Cutoff} {k : ℕ} {f : ArithmeticFunction ℝ} {j : ℤ}

lemma smoothLeft (x : ℝ) (h : x ≤ 2^k/2) : smoothWeight c k x = 0 := by
  have p : (0:ℝ) < 2^k := by positivity
  rw [smoothWeight,c.low _ ((div_le_iff₀ p).mpr (by linarith)),
    c.low _ ((div_le_iff₀ p).mpr (by linarith)),sub_self]

lemma smoothRight (x : ℝ) (h : 2*2^k ≤ x) : smoothWeight c k x = 0 := by
  have p : (0:ℝ) < 2^k := by positivity
  rw [smoothWeight,c.high _ ((le_div_iff₀ p).mpr (by linarith)),
    c.high _ ((le_div_iff₀ p).mpr (by linarith)),sub_self]

omit [NeZero q] in
lemma profile_left (t : ℝ) (h : (q:ℝ)*t ≤ 2^k/2) : profile q c k f j t = 0 := by
  simp only [profile, smoothLeft _ h, zero_mul, Complex.ofReal_zero]

lemma profile_compact : HasCompactSupport (profile q c k f j) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply HasCompactSupport.intro (isCompact_Icc (a := (2:ℝ)^k/2/q) (b := 2*2^k/q))
  intro t ht
  by_cases h : t < (2:ℝ)^k/2/q
  · apply profile_left
    rw [mul_comm]
    exact (lt_div_iff₀ qp).mp h |>.le
  have hu : 2*2^k/q < t := lt_of_not_ge fun b => ht ⟨le_of_not_gt h,b⟩
  have t₁ : 2*2^k ≤ (q:ℝ)*t := by rw [mul_comm (q:ℝ)]; exact ((div_lt_iff₀ qp).mp hu).le
  simp only [profile, smoothRight _ t₁, zero_mul, Complex.ofReal_zero]

lemma complex_lift {u : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => (u y : ℂ)) x :=
  (Complex.ofRealCLM.contDiff.contDiffAt).comp x h

lemma profile_smooth (hc : ContDiff ℝ ∞ c.g) :
    ContDiff ℝ ∞ (profile q c k f j) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases z : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (by positivity : (0:ℝ)<2^k/2/q)] with t h
    apply profile_left
    rw [mul_comm]
    exact ((lt_div_iff₀ qp).mp h).le
  have m : ContDiffAt ℝ ∞ (fun y : ℝ => (q:ℝ)*y) x := contDiffAt_const.mul contDiffAt_id
  have l := m.log (mul_ne_zero qp.ne' z)
  have w : ContDiffAt ℝ ∞ (fun y : ℝ => smoothWeight c k (q*y)) x :=
    (hc.contDiffAt.comp x (m.div_const _)).sub
      (hc.contDiffAt.comp x ((contDiffAt_const.mul m).div_const _))
  have b : ContDiffAt ℝ ∞ (fun y : ℝ => amplitude f (q*y)) x := by
    unfold amplitude
    split
    · exact l
    · exact contDiffAt_const
  exact (complex_lift (w.mul b)).mul
    (((contDiffAt_const.mul (complex_lift ((l.div_const 32).mul contDiffAt_const))).mul
      contDiffAt_const).cexp)

def scaled (q : ℕ) [NeZero q] (c : Cutoff) (hc : ContDiff ℝ ∞ c.g)
    (k : ℕ) (f : ArithmeticFunction ℝ) (j : ℤ) : 𝓢(ℝ, ℂ) :=
  (profile_compact (q:=q) (k:=k) (c:=c) (f:=f) (j:=j)).toSchwartzMap (profile_smooth hc)

lemma amplitude_nat (kind : f = (ζ : ArithmeticFunction ℝ) ∨ f = ArithmeticFunction.log)
    {n : ℕ} (hn : n ≠ 0) : amplitude f n = f n := by
  unfold amplitude
  split
  · rename_i h
    rw [h, ArithmeticFunction.log_apply]
  · rename_i h
    rw [kind.resolve_right h, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn]
    norm_num

/-- No sampling or interpolation hypothesis remains for the two smooth
    arithmetic inputs in the five-term decomposition. -/
theorem scaledGrid (hc : ContDiff ℝ ∞ c.g)
    (kind : f = (ζ : ArithmeticFunction ℝ) ∨ f = ArithmeticFunction.log) :
    Grid q j (c.packet f k) (scaled q c hc k f j) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  constructor
  · intro t ht
    exact profile_left _ ((mul_neg_of_pos_of_neg qp ht).le.trans (by positivity))
  · intro n
    change profile q c k f j ((n:ℝ)/q) = _
    have r := congrArg (fun y : ℂ => y * e (log n / 32 * j)) (c.packet_exact f k n)
    rw [ite_mul, zero_mul] at r
    rw [r]
    unfold profile
    rw [mul_div_cancel₀ _ qp.ne']
    by_cases h : n = 0
    · subst n
      simp [smoothLeft (k := k) 0 (by positivity)]
    · rw [amplitude_nat kind h]
      rfl

end

section
variable {q : ℕ} [NeZero q] {p : Poly} {z : Sample q} {F : 𝓢(ℝ, ℂ)}

/-! ### PrimitiveDual -/

def mode (z : Sample q) (F : 𝓢(ℝ, ℂ)) (l : ℤ) :=
  shiftedGaussSum (ch z) (l : ZMod q) * (𝓕 F) l

def multiplier (z : Sample q) (s : ℤ) :=
  shiftedGaussSum (ch z) 1 * conj (ch z (s : ZMod q))

def twisted (F : 𝓢(ℝ, ℂ)) (j s : ℤ) (n : ℕ) :=
  (𝓕 F) ((s:ℝ)*n) * e (log n / 32 * j)

def dualCoeff (z : Sample q) (F : 𝓢(ℝ, ℂ)) (s : ℤ) (n : ℕ) :=
  multiplier z s * twisted F z.2 s n

lemma multiplier_norm (prim : (ch z).IsPrimitive) (s : ℤ) :
    ‖multiplier z s‖ ≤ √(q:ℝ) := by
  rw [multiplier, norm_mul, norm_gaussSum_one_of_isPrimitive prim, Complex.norm_conj]
  exact mul_le_of_le_one_right (by positivity) (norm_char_le_one ..)

lemma mode_bound (prim : (ch z).IsPrimitive) (l : ℤ) :
    ‖mode z F l‖ ≤ √(q:ℝ) * ‖(𝓕 F) l‖ := by
  rw [mode, norm_mul, gaussSum_eq_star_mul_of_isPrimitive prim, mul_comm (star _), Complex.star_def]
  exact mul_le_mul_of_nonneg_right (multiplier_norm prim l) (norm_nonneg _)

lemma mode_summable (prim : (ch z).IsPrimitive) :
    Summable (mode z F) :=
  Summable.of_norm_bounded ((fourier_sum F).norm.mul_left (√(q:ℝ))) (mode_bound prim)

theorem zero_mode (prim : (ch z).IsPrimitive) (hq : q ≠ 1) :
    mode z F 0 = 0 := by
  rw [mode, gaussSum_eq_star_mul_of_isPrimitive prim, Int.cast_zero,
    DirichletCharacter.map_zero' _ hq, star_zero, zero_mul,zero_mul]

/-- The log twist goes inside the smooth coefficient, leaving exactly
    the conjugate of the phase in the already verified short moment. -/
theorem mode_signed (prim : (ch z).IsPrimitive) (s : ℤ) (n : ℕ) :
    mode z F (s*n) = dualCoeff z F s n * conj (phase q n z) := by
  have h (x : ℝ) : e x * conj (e x) = 1 := by
    rw [Complex.mul_conj',norm_e]
    norm_num
  rw [mode,gaussSum_eq_star_mul_of_isPrimitive prim]
  simp only [Int.cast_mul, Int.cast_natCast,
    map_mul,Complex.star_def,dualCoeff,multiplier,twisted,phase,wave]
  let u := log n/32*z.2
  calc
    _ = conj (ch z (s:ZMod q)) * conj (ch z (n:ZMod q)) * shiftedGaussSum (ch z) 1 *
        (𝓕 F) ((s:ℝ)*n) * (e u * conj (e u)) := by rw [h,mul_one]
    _ = _ := by unfold u; ring

theorem Grid.split (g : Grid q z.2 p F) (prim : (ch z).IsPrimitive) :
    p.eval z - mode z F 0 =
      (∑' n : ℕ, mode z F ((n:ℤ)+1)) + (∑' n : ℕ, mode z F (-((n:ℤ)+1))) := by
  obtain ⟨pos,neg⟩ := summable_int_iff_summable_nat_and_neg.mp (mode_summable (F:=F) prim)
  have ns : Summable fun n : ℕ => mode z F (-((n:ℤ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr neg
  rw [g.poisson z rfl]
  change (∑' l : ℤ, mode z F l) - _ = _
  rw [tsum_of_nat_of_neg_add_one pos ns, pos.tsum_eq_zero_add]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  abel

end

section
variable {α β : Type*}

/-! ### PrefixFourth -/

/-- Two finite Cauchy inequalities give the fourth-moment loss. -/
lemma fourth_sum (s : Finset α) (v : α → ℂ) :
    ‖∑ i ∈ s, v i‖^4 ≤ (s.card:ℝ)^3 * ∑ i ∈ s, ‖v i‖^4 := by
  have sqsum (f : α → ℝ) : (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ)*∑ i ∈ s, f i^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  calc
    _ ≤ (∑ i ∈ s, ‖v i‖)^4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _
    _ = ((∑ i ∈ s, ‖v i‖)^2)^2 := by ring
    _ ≤ ((s.card:ℝ)*∑ i ∈ s, ‖v i‖^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (sqsum _) _
    _ ≤ _ := by
      rw [mul_pow]
      have t := sqsum (fun i => ‖v i‖^2)
      simp only [← pow_mul] at t
      exact (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans_eq (by norm_num; ring)

lemma fourth_sub (a b : ℂ) : ‖a-b‖^4 ≤ 8*(‖a‖^4+‖b‖^4) := by
  have t := fourth_sum (univ : Finset Bool) (fun x => if x then a else -b)
  simp [sub_eq_add_neg] at t ⊢
  norm_num at t
  exact t

lemma fourth_grid (s : Finset α) (w : Finset β) (v : α → β → ℂ) {P : ℝ}
    (u : ∀ i ∈ s, ∑ z ∈ w, ‖v i z‖^4 ≤ P) :
    (∑ z ∈ w, ‖∑ i ∈ s, v i z‖^4) ≤ (s.card:ℝ)^4 * P := by
  refine (sum_le_sum fun z _ => fourth_sum s (fun i => v i z)).trans ?_
  rw [← mul_sum, sum_comm]
  have h := sum_le_sum u
  rw [sum_const, nsmul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (s.card:ℝ)^3)).trans_eq (by ring)

lemma fourth_product (w : Finset β) (v u : β → ℂ) {D P : ℝ}
    (hv : ∀ z ∈ w, ‖v z‖ ≤ D) (hu : (∑ z ∈ w, ‖u z‖^4) ≤ P) :
    (∑ z ∈ w, ‖v z*u z‖^4) ≤ D^4*P := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ D^4))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv z hz) _) (by positivity)

variable {q J R : ℕ} [NeZero q] {W : Finset (Sample q)}

def prefixSum (q R t : ℕ) (z : Sample q) :=
  ∑ i ∈ range t, conj (phase q (R+i) z)

def prefixCost (q J R : ℕ) : ℝ :=
  128*(1+log (4*(R:ℝ)^2))^3*R^2*((q:ℝ)*J+4*(R:ℝ)^2)

theorem prefixFourth (hR : 1 ≤ R) (hj : 1 ≤ J) (hw : Heights W J) {t : ℕ} (ht : t ≤ R) :
    (∑ z ∈ W, ‖prefixSum q R t z‖^4) ≤ prefixCost q J R := by
  let p : Poly := ⟨Ico R (R+t),fun _ => 1⟩
  have rp : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have a : Shape q 1 R (p.unitsOnly q) := by
    apply Shape.dyadic (by linarith)
    intro n hn
    obtain ⟨u,d⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ : R ≤ n ∧ n < R+t := mem_Ico.mp u
    refine ⟨?_,?_,d⟩
    · have y : (R:ℝ) ≤ n := by exact_mod_cast lo
      linarith
    · exact_mod_cast (show n ≤ 2*R by omega)
  have eq (z : Sample q) : prefixSum q R t z = conj ((p.unitsOnly q).eval z) := by
    rw [Poly.eval_unitsOnly,prefixSum,Poly.eval]
    simp only [p,one_mul,map_sum,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  have v := shortFourth a rp (show (0:ℝ) ≤ 1 by norm_num)
    (fun _ _ => by simp [Poly.unitsOnly,p]) hj hw
  simp only [eq,Complex.norm_conj,prefixCost]
  simpa only [one_pow,mul_one] using v

end

section
variable {α : Type*}

/-! ### DualBlock -/

/-- A common test of the fourth moment on a finite set. -/
def fourthMass (W : Finset α) (f : α → ℂ) := ∑ z ∈ W, ‖f z‖^4

lemma fourth_add (a b : ℂ) : ‖a+b‖^4 ≤ 8*(‖a‖^4+‖b‖^4) := by
  simpa only [sub_neg_eq_add,norm_neg] using fourth_sub a (-b)

lemma fourth_pair (W : Finset α) (f g : α → ℂ) {P Q : ℝ}
    (h : fourthMass W f ≤ P) (k : fourthMass W g ≤ Q) :
    fourthMass W (fun z => f z + g z) ≤ 8*(P+Q) := by
  unfold fourthMass at *
  refine (sum_le_sum fun z _ => fourth_add (f z) (g z)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add h k) (by norm_num)

variable {q J R : ℕ} [NeZero q] {W : Finset (Sample q)}

/-- Summation by parts on a positive dyadic interval. The difference
    term is charged R times, each with coefficient at most D/R. -/
theorem abelFourth (hR : 1 ≤ R) (hj : 1 ≤ J) (hw : Heights W J)
    (c : Sample q → ℕ → ℂ) {D : ℝ} (_hd : 0 ≤ D)
    (size : ∀ z ∈ W, ∀ n ∈ Ico R (2*R), ‖c z n‖ ≤ D)
    (step : ∀ z ∈ W, ∀ n ∈ Ico R (2*R-1), ‖c z (n+1) - c z n‖ ≤ D/R) :
    fourthMass W (fun z => ∑ n ∈ Ico R (2*R), c z n * conj (phase q n z)) ≤
      16*D^4*prefixCost q J R := by
  let f (z : Sample q) := c z (R+(R-1)) * prefixSum q R R z
  let a (i : ℕ) (z : Sample q) := (c z (R+i+1)-c z (R+i)) * prefixSum q R (i+1) z
  have eq (z : Sample q) : (∑ n ∈ Ico R (2*R), c z n * conj (phase q n z)) =
      f z - ∑ i ∈ range (R-1), a i z := by
    rw [sum_Ico_eq_sum_range, show 2*R-R=R by omega]
    simpa only [smul_eq_mul, f, a, prefixSum, Nat.add_assoc] using
      sum_range_by_parts (fun i => c z (R+i)) (fun i => conj (phase q (R+i) z)) R
  have main : fourthMass W f ≤ D^4*prefixCost q J R :=
    fourth_product W _ _ (fun z hz => size z hz _ (mem_Ico.mpr (by omega)))
      (prefixFourth hR hj hw le_rfl)
  have inner (i : ℕ) (hi : i ∈ range (R-1)) :
      (∑ z ∈ W, ‖a i z‖^4) ≤ (D/R)^4*prefixCost q J R := by
    have ui := mem_range.mp hi
    exact fourth_product W _ _ (fun z hz => step z hz (R+i) (mem_Ico.mpr (by omega)))
      (prefixFourth (t := i+1) hR hj hw (by omega))
  have rem : fourthMass W (fun z => ∑ i ∈ range (R-1), a i z) ≤ D^4*prefixCost q J R := by
    have rp : 0 < (R:ℝ) := by exact_mod_cast hR
    have ph : 0 ≤ prefixCost q J R := le_trans
      (by positivity : 0 ≤ ∑ z ∈ W, ‖prefixSum q R R z‖^4) (prefixFourth hR hj hw le_rfl)
    refine (fourth_grid _ W a inner).trans ?_
    rw [card_range]
    have l : ((R-1:ℕ):ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
    calc
      _ ≤ (R:ℝ)^4*((D/R)^4*prefixCost q J R) := by gcongr
      _ = _ := by field_simp
  unfold fourthMass at *
  simp only [eq]
  refine (sum_le_sum fun z _ => fourth_sub (f z) (∑ i ∈ range (R-1), a i z)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add main rem) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
    (by ring)

def envelope (M H L R : ℝ) := L*M/(√H*(1+M*R/H)^2)

def bandCost (M H A : ℝ) := 16384*A^4*M^2*H

lemma shell_scaling {M H R : ℝ} (mp : 0 < M) (hp : 0 < H) (rp : 0 < R)
    (long : H ≤ M^2) :
    M^4*R^2*(H+R^2) ≤ 2*M^2*H^3*(1+M*R/H)^8 := by
  let b := 1+M*R/H
  have b1 : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have bp : 0 < b := by linarith
  have v : M*R ≤ H*b := by
    unfold b
    rw [mul_add, mul_div_cancel₀ _ hp.ne']
    linarith
  have sq := pow_le_pow_left₀ (by positivity) v 2
  rw [mul_pow,mul_pow] at sq
  have rr : R^2 ≤ H*b^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith [mul_le_mul_of_nonneg_right long (sq_nonneg R)]
  have hh : H+R^2 ≤ 2*H*b^2 := by
    have t := le_mul_of_one_le_right hp.le (one_le_pow₀ (n:=2) b1)
    linarith
  calc
    _ = M^2*(M^2*R^2)*(H+R^2) := by ring
    _ ≤ M^2*(H^2*b^2)*(2*H*b^2) := by gcongr
    _ = 2*M^2*H^3*b^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b1 (by decide : 4 ≤ 8)) (by positivity)

/-- With H=qU, the ordinary prefix estimate is used at height 2U. -/
theorem block_price {M A L : ℝ} {U : ℕ} (hu : 1 ≤ U) (hr : 1 ≤ R)
    (mp : 0 < M) (long : (q:ℝ)*U ≤ M^2) (loss : L^4 ≤ A)
    (lg : 1+log (4*(R:ℝ)^2) ≤ A) :
    16 * envelope M ((q:ℝ)*U) L R ^ 4 * prefixCost q (2*U) R ≤
      bandCost M ((q:ℝ)*U) A := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have up : 0 < (U:ℝ) := by exact_mod_cast hu
  have rp : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have a := (show 0 ≤ L^4 by positivity).trans loss
  have lp : 0 ≤ 1+log (4*(R:ℝ)^2) := by
    linarith [log_nonneg (show 1 ≤ 4*(R:ℝ)^2 by nlinarith)]
  let H := (q:ℝ)*U
  have hp : 0 < H := mul_pos qp up
  have sc := shell_scaling mp hp (by linarith : 0 < (R:ℝ)) long
  have e : envelope M H L R ^4 = L^4*M^4/(H^2*(1+M*R/H)^8) := by
    rw [envelope, div_pow, mul_pow, mul_pow, show (4:ℕ)=2*2 by rfl]
    rw [pow_mul (√H),sq_sqrt hp.le]
    ring
  rw [e,prefixCost]
  push_cast
  have t : (q:ℝ)*(2*U)+4*(R:ℝ)^2 ≤ 4*(H+(R:ℝ)^2) := by unfold H; nlinarith
  calc
    _ ≤ 16*(A*M^4/(H^2*(1+M*R/H)^8))*(128*A^3*R^2*(4*(H+(R:ℝ)^2))) := by gcongr
    _ = 8192*A^4*(M^4*(R:ℝ)^2*(H+(R:ℝ)^2))/(H^2*(1+M*R/H)^8) := by ring
    _ ≤ 8192*A^4*(2*M^2*H^3*(1+M*R/H)^8)/(H^2*(1+M*R/H)^8) := by gcongr
    _ = bandCost M H A := by
      have bp : 0 < 1+M*R/H := by positivity
      unfold bandCost
      field_simp
      ring

end

section
open Filter

/-! ### DualTail -/

/-- Both inequalities involve only the Fourier transform of one real
    profile. There is no character sum or fourth moment in this input. -/
structure Oscillation (F : 𝓢(ℝ, ℂ)) (j s : ℤ) (q U : ℕ) (M L : ℝ) : Prop where
  size : ∀ n : ℕ, 1 ≤ n →
    √(q:ℝ) * ‖twisted F j s n‖ ≤ envelope M ((q:ℝ)*U) L n
  step : ∀ n : ℕ, 1 ≤ n →
    √(q:ℝ) * ‖twisted F j s (n+1) - twisted F j s n‖ ≤ envelope M ((q:ℝ)*U) L n / n

variable {q U R : ℕ} [NeZero q] {M H L : ℝ} {s : ℤ}
  {z : Sample q} {F : 𝓢(ℝ, ℂ)}

lemma envelope_anti (mp : 0 < M) (hp : 0 < H) (lp : 0 ≤ L) {r n : ℝ}
    (hr : 0 < r) (le : r ≤ n) :
    envelope M H L n ≤ envelope M H L r := by
  unfold envelope
  gcongr

lemma envelope_tail (mp : 0 < M) (hp : 0 < H) (lp : 0 ≤ L)
    (long : H ≤ M^2) {n : ℝ} (hn : 0 < n) :
    envelope M H L n ≤ L*H/n^2 := by
  have t := (sqrt_le_iff.mpr ⟨mp.le,long⟩ : √H ≤ M)
  have h : H ≤ √H*M := (sq_sqrt hp.le).symm.trans_le (by
    rw [sq]; exact mul_le_mul_of_nonneg_left t (by positivity))
  unfold envelope
  calc
    _ ≤ L*M/(√H*(M*n/H)^2) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by gcongr; linarith)
    _ ≤ _ := by
      have sp : 0 < √H := by positivity
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h lp]

lemma dual_bound (prim : (ch z).IsPrimitive) (o : Oscillation F z.2 s q U M L)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖dualCoeff z F s n‖ ≤ envelope M ((q:ℝ)*U) L n := by
  rw [dualCoeff,norm_mul]
  exact (mul_le_mul_of_nonneg_right (multiplier_norm prim s) (norm_nonneg _)).trans (o.size n hn)

lemma dual_step (prim : (ch z).IsPrimitive) (o : Oscillation F z.2 s q U M L)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖dualCoeff z F s (n+1) - dualCoeff z F s n‖ ≤ envelope M ((q:ℝ)*U) L n / n := by
  rw [dualCoeff,dualCoeff,← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_right (multiplier_norm prim s) (norm_nonneg _)).trans (o.step n hn)

lemma signed_bound (prim : (ch z).IsPrimitive) (o : Oscillation F z.2 s q U M L)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖mode z F (s*n)‖ ≤ envelope M ((q:ℝ)*U) L n := by
  rw [mode_signed prim,norm_mul,Complex.norm_conj]
  have t : ‖phase q n z‖ ≤ 1 := by
    simp only [phase,wave,norm_mul,norm_e,mul_one]
    exact norm_char_le_one ..
  exact (mul_le_of_le_one_right (norm_nonneg _) t).trans (dual_bound prim o hn)

lemma signed_summable (prim : (ch z).IsPrimitive) (hs : s ≠ 0) :
    Summable fun n : ℕ => mode z F (s*(n:ℤ)) := by
  refine (mode_summable (F:=F) prim).comp_injective (i := fun n : ℕ => s*(n:ℤ)) ?_
  exact fun _ _ h => Int.ofNat_injective (mul_left_cancel₀ hs h)

/-- Explicit tail estimate. A finite telescope is passed to the limit,
    with no absolute convergence assumptions on any interchanged family. -/
lemma inverse_square_tail {v : ℕ → ℂ} (hv : Summable v)
    {N : ℕ} (hn : 1 ≤ N) {B : ℝ} (hb : 0 ≤ B)
    (le : ∀ n : ℕ, 1 ≤ n → ‖v n‖ ≤ B/(n:ℝ)^2) :
    ‖∑' i : ℕ, v (i+N)‖ ≤ 2*B/N := by
  have su := (summable_nat_add_iff N).mpr hv
  refine le_of_tendsto su.hasSum.tendsto_sum_nat.norm (Eventually.of_forall fun m => ?_)
  have bound (m : ℕ) :
      (∑ i ∈ range m, ‖v (i+N)‖) ≤ 2*B/N - 2*B/(m+N:ℕ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have np : 1 ≤ (↑(m+N:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+N by omega)
      have diff : B/(↑(m+N:ℕ):ℝ)^2 ≤ 2*B/(↑(m+N:ℕ):ℝ)-2*B/(↑(m.succ+N:ℕ):ℝ) := by
        rw [Nat.succ_add,Nat.cast_succ]
        have np' : 0 < (↑(m+N:ℕ):ℝ) := by linarith
        field_simp
        nlinarith
      linarith only [ih, diff, le (m+N) (by omega)]
  exact (norm_sum_le ..).trans ((bound m).trans (sub_le_self _ (by positivity)))

lemma tail_small (prim : (ch z).IsPrimitive) (hs : s ≠ 0)
    (o : Oscillation F z.2 s q U M L) (mp : 0 < M) (lp : 0 ≤ L)
    (hu : 1 ≤ U) (long : (q:ℝ)*U ≤ M^2) {N : ℕ} (hn : q*U ≤ N) :
    ‖∑' i : ℕ, mode z F (s*↑(i+N:ℕ))‖ ≤ 2*L := by
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  have np : 1 ≤ N := (Nat.mul_pos qp hu).trans_le hn
  have hp : 0 < (q:ℝ)*U := by exact_mod_cast Nat.mul_pos qp hu
  have e : (q:ℝ)*U ≤ N := by exact_mod_cast hn
  refine (inverse_square_tail (signed_summable prim hs) np
    (mul_nonneg lp hp.le) (fun n h => (signed_bound prim o h).trans
      (envelope_tail mp hp lp long (by exact_mod_cast h)))).trans ?_
  rw [div_le_iff₀ (hp.trans_le e)]
  exact (le_of_eq (mul_assoc (2:ℝ) L ((q:ℝ)*U)).symm).trans
    (mul_le_mul_of_nonneg_left e (by positivity))

end

section

/-! ### FrequencyBands -/

variable {q U R : ℕ} [NeZero q] {W : Finset (Sample q)}
  {M A X L : ℝ} {s : ℤ} {F : Sample q → 𝓢(ℝ, ℂ)}

lemma dyadic_sum (f : ℕ → ℂ) (K : ℕ) :
    (∑ k ∈ range K, ∑ n ∈ Ico (2^k) (2*2^k), f n) = ∑ n ∈ Ico 1 (2^K), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, pow_succ']
    exact sum_Ico_consecutive _ (Nat.one_le_pow _ _ (by decide)) (by omega)

lemma dyadic_series {f : ℕ → ℂ} (hf : Summable f) (K : ℕ) :
    (∑' n : ℕ, f (n+1)) =
      (∑ k ∈ range K, ∑ n ∈ Ico (2^k) (2*2^k), f n) +
        (∑' n : ℕ, f (n+2^K)) := by
  have h : 1 ≤ 2^K := Nat.one_le_pow _ _ (by decide)
  rw [dyadic_sum, sum_Ico_eq_sub _ h, sum_range_one]
  have e := hf.sum_add_tsum_nat_add (2^K)
  rw [hf.tsum_eq_zero_add] at e
  exact add_left_cancel (a := f 0) (by rw [← e]; abel)

lemma levels_nat (b : LogBudget X A) {N : ℕ} (n1 : 1 ≤ N) (up : (N:ℝ) ≤ X^2) :
    ((Nat.log 2 N + 1:ℕ):ℝ) ≤ A := by
  simpa using b.levels (show 1 ≤ (N:ℝ) by exact_mod_cast n1) up

/-- Numerical logarithmic costs only. No bound on a divisor function
    is required to apply the moment estimate. -/
structure LogCost (N : ℕ) (A : ℝ) : Prop where
  one : 1 ≤ A
  levels : ((Nat.log 2 N+1:ℕ):ℝ) ≤ A
  square : ∀ r : ℕ, 1 ≤ r → r ≤ N → 1+log (4*(r:ℝ)^2) ≤ A

lemma LogCost.mono {B N : ℕ} (a : LogCost N A) (le : B ≤ N) : LogCost B A := by
  refine ⟨a.one, ?_, fun r hr u => a.square r hr (u.trans le)⟩
  exact le_trans (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right le) 1)) a.levels

lemma LogBudget.logCost (b : LogBudget X A) {N : ℕ} (p : 1 ≤ N) (u : (N:ℝ) ≤ X^2) :
    LogCost N A := by
  exact ⟨b.one, levels_nat b p u, fun r hr h => b.logSquare (by exact_mod_cast hr)
    ((Nat.cast_le.mpr h).trans u)⟩

/-- One side of the Fourier series on one height band. -/
structure Side (W : Finset (Sample q)) (F : Sample q → 𝓢(ℝ, ℂ))
    (s : ℤ) (U : ℕ) (M A L : ℝ) : Prop where
  budget : LogCost (q*U) A
  mp : 1 ≤ M
  up : 1 ≤ U
  long : (q:ℝ)*U ≤ M^2
  lp : 0 ≤ L
  loss : L^4 ≤ A
  sn : s ≠ 0
  ht : Heights W (2*U)
  primitive : ∀ z ∈ W, (ch z).IsPrimitive
  osc : ∀ z ∈ W, Oscillation (F z) z.2 s q U M L

def chunk (F : Sample q → 𝓢(ℝ, ℂ)) (s : ℤ) (R : ℕ) (z : Sample q) :=
  ∑ n ∈ Ico R (2*R), mode z (F z) (s*n)

theorem Side.chunk_bound (b : Side W F s U M A L) (rp : 1 ≤ R)
    (ru : R ≤ q*U) : fourthMass W (chunk F s R) ≤ bandCost M ((q:ℝ)*U) A := by
  have mp : 0 < M := by linarith [b.mp]
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  have hp : 0 < (q:ℝ)*U := by exact_mod_cast Nat.mul_pos qp b.up
  have r : 1 ≤ (R:ℝ) := by exact_mod_cast rp
  have lg := b.budget.square R rp ru
  have lp := b.lp
  let D := envelope M ((q:ℝ)*U) L R
  have d : 0 ≤ D := by unfold D envelope; positivity
  refine le_trans ?_ (block_price b.up rp mp b.long b.loss lg)
  have eq (z : Sample q) (hz : z ∈ W) : chunk F s R z =
      ∑ n ∈ Ico R (2*R), dualCoeff z (F z) s n * conj (phase q n z) :=
    sum_congr rfl fun n _ => mode_signed (b.primitive z hz) s n
  unfold fourthMass
  rw [sum_congr rfl (fun z hz => congrArg (fun a : ℂ => ‖a‖^4) (eq z hz))]
  refine abelFourth rp (by have := b.up; omega) b.ht (fun z => dualCoeff z (F z) s) d ?_ ?_
  · intro z hz n hn
    have u := (mem_Ico.mp hn).1
    exact (dual_bound (b.primitive z hz) (b.osc z hz) (rp.trans u)).trans
      (envelope_anti mp hp lp (by linarith : 0 < (R:ℝ)) (by exact_mod_cast u))
  · intro z hz n hn
    have u := (mem_Ico.mp hn).1
    have un : (R:ℝ) ≤ n := by exact_mod_cast u
    refine (dual_step (b.primitive z hz) (b.osc z hz) (rp.trans u)).trans ?_
    refine (div_le_div_of_nonneg_right (envelope_anti mp hp lp
      (by linarith : 0 < (R:ℝ)) un) (Nat.cast_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left d (by linarith) un

def sideSeries (F : Sample q → 𝓢(ℝ, ℂ)) (s : ℤ) (z : Sample q) :=
  ∑' n : ℕ, mode z (F z) (s*↑(n+1:ℕ))

theorem Side.fourth_bound (b : Side W F s U M A L) :
    fourthMass W (sideSeries F s) ≤ 262144*A^8*M^2*((q:ℝ)*U) := by
  let K := Nat.log 2 (q*U) + 1
  let v (z : Sample q) := ∑ k ∈ range K, chunk F s (2^k) z
  let t (z : Sample q) := ∑' n : ℕ, mode z (F z) (s*↑(n+2^K:ℕ))
  let H := (q:ℝ)*U
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  have pp : 1 ≤ q*U := Nat.mul_pos qp b.up
  have hp : 0 < H := by unfold H; exact_mod_cast pp
  have mp : 0 < M := by linarith [b.mp]
  have a := b.budget.one
  have ap : 0 < A := by linarith
  have ka : (K:ℝ) ≤ A := b.budget.levels
  have hk : q*U ≤ 2^K := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (q*U)).le
  have sm (z : Sample q) (hz : z ∈ W) : sideSeries F s z = v z + t z :=
    dyadic_series (signed_summable (b.primitive z hz) b.sn) K
  have mv : fourthMass W v ≤ 16384*A^8*M^2*H := by
    have d (k : ℕ) (h : k ∈ range K) :
        fourthMass W (chunk F s (2^k)) ≤ bandCost M H A := by
      have l : k ≤ Nat.log 2 (q*U) := Nat.le_of_lt_succ (mem_range.mp h)
      exact b.chunk_bound (Nat.one_le_pow _ _ (by decide))
        ((Nat.pow_le_pow_right (by decide : 0 < 2) l).trans
          (Nat.pow_log_le_self _ (by omega)))
    refine (fourth_grid (range K) W (fun k => chunk F s (2^k)) d).trans ?_
    rw [card_range]
    calc
      _ ≤ A^4 * bandCost M H A := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ka _) (by unfold bandCost; positivity)
      _ = _ := by unfold bandCost; ring
  have mt : fourthMass W t ≤ 16384*A^8*M^2*H := by
    have wt : (W.card:ℝ) ≤ 6*H := by
      have u := b.ht.size (by have := b.up; omega)
      push_cast at u
      unfold H; linarith
    have le : 96*L^4 ≤ 16384*A^8*M^2 := by
      have l := b.loss.trans (show A ≤ A^8 by
        simpa using pow_le_pow_right₀ a (show 1 ≤ 8 by decide))
      have h := le_mul_of_one_le_right (show 0 ≤ A^8 by positivity)
        (one_le_pow₀ (n:=2) b.mp)
      nlinarith [show 0 ≤ L^4 by positivity]
    calc
      _ ≤ ∑ _ ∈ W, (2*L)^4 := by
        refine sum_le_sum fun z hz => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (tail_small (b.primitive z hz) b.sn
          (b.osc z hz) mp b.lp b.up b.long hk) 4
      _ ≤ 6*H*(2*L)^4 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right wt (by positivity)
      _ = 96*L^4*H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right le hp.le
  unfold fourthMass
  rw [sum_congr rfl (fun z hz => congrArg (fun a : ℂ => ‖a‖^4) (sm z hz))]
  exact (fourth_pair W v t mv mt).trans_eq (by unfold H; ring)

end

section

/-! ### LongFourth -/

variable {q J U : ℕ} [NeZero q] {W : Finset (Sample q)}
  {M A L : ℝ} {F : Sample q → 𝓢(ℝ, ℂ)} {p : Poly}

def hLevel (j : ℤ) := Nat.log 2 (max 1 j.natAbs)

def hScale (j : ℤ) := 2^(hLevel j)

lemma hScale_range (j : ℤ) :
    hScale j ≤ max 1 j.natAbs ∧ max 1 j.natAbs < 2*hScale j := by
  have a : 1 ≤ max 1 j.natAbs := le_max_left ..
  exact ⟨Nat.pow_log_le_self 2 (by omega), by
    simpa only [pow_succ',hScale,hLevel] using
      Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (max 1 j.natAbs)⟩

def heightBand (W : Finset (Sample q)) (k : ℕ) := W.filter fun z => hLevel z.2 = k

omit [NeZero q] in
lemma band_heights (W : Finset (Sample q)) (k : ℕ) :
    Heights (heightBand W k) (2*2^k) := by
  intro z hz
  have l := (hScale_range z.2).2
  rw [hScale,(mem_filter.mp hz).2] at l
  omega

omit [NeZero q] in
lemma Heights.levels (hj : 1 ≤ J) (hw : Heights W J) :
    ∀ z ∈ W, hLevel z.2 ∈ Finset.range (Nat.log 2 J+1) := by
  intro z hz
  have h := hw z hz
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by omega : max 1 z.2.natAbs ≤ J)))

/-- The four analytic inputs are scalar estimates for the two signs.
    The function F z itself is the actual scaled Schwartz function. -/
structure Transform (p : Poly) (F : Sample q → 𝓢(ℝ, ℂ)) (W : Finset (Sample q))
    (J : ℕ) (M A L : ℝ) : Prop where
  logs : LogCost (q*J) A
  mp : 1 ≤ M
  hj : 1 ≤ J
  ht : Heights W J
  long : (q:ℝ)*J ≤ M^2
  lp : 0 ≤ L
  loss : L^4 ≤ A
  prim : ∀ z ∈ W, (ch z).IsPrimitive
  grid : ∀ z ∈ W, Grid q z.2 p (F z)
  osc : ∀ z ∈ W, ∀ s : ℤ, s = 1 ∨ s = -1 →
    Oscillation (F z) z.2 s q (hScale z.2) M L

omit [NeZero q] in
theorem Transform.side (a : Transform p F W J M A L) {k : ℕ}
    (hk : k ∈ range (Nat.log 2 J+1)) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Side (heightBand W k) F s (2^k) M A L := by
  have j := a.hj
  have t : k ≤ Nat.log 2 J := Nat.le_of_lt_succ (mem_range.mp hk)
  have l : 2^k ≤ J := (Nat.pow_le_pow_right (by decide : 0 < 2) t).trans
    (Nat.pow_log_le_self 2 (by omega))
  have h := Nat.mul_le_mul_left q l
  have g : (q:ℝ)*(↑(2^k:ℕ):ℝ) ≤ (q:ℝ)*J := by exact_mod_cast h
  refine ⟨a.logs.mono h,a.mp,Nat.one_le_pow _ _ (by decide),g.trans a.long,
    a.lp,a.loss,by omega,band_heights _ _,fun z hz => a.prim z (mem_filter.mp hz).1,?_⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  simpa only [hScale,h₂] using a.osc z h₁ s hs

theorem Transform.band (a : Transform p F W J M A L) {k : ℕ}
    (hk : k ∈ range (Nat.log 2 J+1)) :
    fourthMass (heightBand W k) (fun z => p.eval z - mode z (F z) 0) ≤
      4194304*A^8*M^2*((q:ℝ)*J) := by
  have pos := a.side hk (s:=1) (Or.inl rfl)
  have neg := a.side hk (s:=-1) (Or.inr rfl)
  have e (z : Sample q) (hz : z ∈ heightBand W k) :
      p.eval z - mode z (F z) 0 = sideSeries F 1 z + sideSeries F (-1) z := by
    have h := (mem_filter.mp hz).1
    simpa only [sideSeries,Nat.cast_add,Nat.cast_one,one_mul,neg_one_mul] using
      (a.grid z h).split (a.prim z h)
  unfold fourthMass
  rw [sum_congr rfl (fun z hz => congrArg (fun t : ℂ => ‖t‖^4) (e z hz))]
  refine (fourth_pair _ _ _ pos.fourth_bound neg.fourth_bound).trans ?_
  have u := a.hj
  have h : 2^k ≤ J := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_of_lt_succ (mem_range.mp hk))).trans (Nat.pow_log_le_self 2 (by omega))
  calc
    _ = 4194304*A^8*M^2*((q:ℝ)*↑(2^k:ℕ)) := by ring
    _ ≤ _ := by gcongr

/-- Fourth moment over all heights, after subtracting the zero mode.
    A only has to cover the indicated logarithms and L^4. -/
theorem longFourth (a : Transform p F W J M A L) :
    (∑ z ∈ W, ‖p.eval z - mode z (F z) 0‖^4) ≤
      4194304*A^9*M^2*((q:ℝ)*J) := by
  rw [← sum_fiberwise_of_maps_to (g := fun z => hLevel z.2) (Heights.levels a.hj a.ht)]
  refine (sum_le_sum fun k hk => a.band hk).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  have h := (a.logs.mono (show J ≤ q*J by simpa using Nat.mul_le_mul_right J qp)).levels
  exact (mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ 4194304*A^8*M^2*((q:ℝ)*J))).trans_eq (by ring)

end

section
open Filter
open scoped ArithmeticFunction.zeta

/-! ### PoissonLayers -/

variable {ι : Type*} {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {s : Finset ι}
  {v : ι → ℝ} {k : ι → ℕ} {f : ι → ArithmeticFunction ℝ} {c : Cutoff}
  {X h A : ℝ}

def scaledAt (hc : ContDiff ℝ ∞ c.g) (k : ℕ) (f : ArithmeticFunction ℝ) (z : Sample q) :=
  scaled q c hc k f z.2

def zeroTerm (hc : ContDiff ℝ ∞ c.g) (k : ℕ) (f : ArithmeticFunction ℝ) (z : Sample q) :=
  mode z (scaledAt hc k f z) 0

/-- Retained layers of smooth factors. The zero term is fixed by the
    actual Poisson formula. It cannot be chosen to fit a moment bound. -/
structure RegularLayer (s : Finset ι) (k : ι → ℕ) (f : ι → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (W : Finset (Sample q)) (J : ℕ) (X A : ℝ) : Prop where
  prim : ∀ z ∈ W, (ch z).IsPrimitive
  kept : q = 1 → ∀ i ∈ s, (f i = (ζ : ArithmeticFunction ℝ) ∨ f i = ArithmeticFunction.log) →
    ∀ z ∈ W, 2*‖zeroTerm hc (k i) (f i) z‖ ≤ ‖(packets c f k i).eval z‖
  bounds : ∀ i ∈ s, (f i = (ζ : ArithmeticFunction ℝ) ∨ f i = ArithmeticFunction.log) →
    A*((q:ℝ)*J+X^(2/5:ℝ)) < (lengths k i)^2 →
    ∃ L : ℝ, 0 ≤ L ∧ L^4 ≤ A ∧ ∀ z ∈ W, ∀ sign : ℤ, sign = 1 ∨ sign = -1 →
      Oscillation (scaledAt hc (k i) (f i) z) z.2 sign q (hScale z.2) (lengths k i) L

theorem RegularLayer.toMoment {hc : ContDiff ℝ ∞ c.g}
    (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    (e : RegularLayer s k f hc W J X A) :
    SmoothMoment s k f c W J X A := by
  have xp : 0 < X := by linarith [a.scale]
  have ap : 1 ≤ A := a.one
  have qb := Nat.pos_of_ne_zero (NeZero.ne q)
  have jq : 1 ≤ q*J := Nat.mul_pos qb r.j1
  have height : (q:ℝ)*J ≤ X^2 := by
    have ht : X^(1/2:ℝ) ≤ X := by
      simpa using rpow_le_rpow_of_exponent_le a.scale.le (show (1/2:ℝ) ≤ 1 by norm_num)
    have t : A ≤ X := by linarith [a.budget]
    exact r.height.trans ((mul_le_mul ht t (by linarith) xp.le).trans_eq (sq X).symm)
  have logs := a.logsOnly.logCost jq (by exact_mod_cast height)
  intro i hi kind long
  obtain ⟨L,lp,loss,osc⟩ := e.bounds i hi kind long
  let F : Sample q → 𝓢(ℝ,ℂ) := scaledAt hc (k i) (f i)
  let M := lengths k i
  have up : (q:ℝ)*J ≤ (q:ℝ)*J+X^(2/5:ℝ) := le_add_of_nonneg_right (by positivity)
  have sy : (q:ℝ)*J ≤ M^2 := by
    exact up.trans ((le_mul_of_one_le_left (by positivity) ap).trans long.le)
  have t : Transform (packets c f k i) F W J M A L :=
    ⟨logs,one_le_pow₀ (by norm_num),r.j1,r.heights,sy,lp,loss,e.prim,
      fun _ _ => scaledGrid hc kind,osc⟩
  refine ⟨zeroTerm hc (k i) (f i), ?_, (longFourth t).trans ?_⟩
  · intro z hz
    by_cases he : q = 1
    · exact e.kept he i hi kind z hz
    · rw [zeroTerm,zero_mode (e.prim z hz) he,norm_zero,mul_zero]
      exact norm_nonneg _
  · have p : 0 < A := by linarith
    calc
      _ ≤ (A/16)*A^9*M^2*((q:ℝ)*J+X^(2/5:ℝ)) := by
        have hu : 4194304 ≤ A/16 := by linarith [a.big]
        gcongr
      _ = _ := by unfold M; ring

def poissonLayers (ι : Type*) (X δ θ ν σ : ℝ) : Prop :=
  ∀ {q J : ℕ} [NeZero q] {s : Finset ι} {k : ι → ℕ} {v : ι → ℝ}
    {f : ι → ArithmeticFunction ℝ} {c : Cutoff} {h : ℝ} {W : Finset (Sample q)}
    (hc : ContDiff ℝ ∞ c.g),
    PrimeLayer s v k f c W J X (X^δ) h → RegularLayer s k f hc W J X (X^δ) →
    layerSaving s v (lengths k) W X h θ ν σ

theorem poissonTransfer {δ θ ν σ : ℝ} (a : Allowance X (X^δ))
    (layers : allLayers ι X δ θ ν σ) : poissonLayers ι X δ θ ν σ := by
  intro q J inst s k v f c h W hc r e
  exact primeLayerTransfer a layers r (e.toMoment r a)

end

end GoldbachReview
end
