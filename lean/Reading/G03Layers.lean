import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DivisorProblems.DivisorPowerMeans
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.ExponentialSums.LinearAndWeyl
import G02Selection
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! # 03　有限卷积与素数层

从子乘积和短四次矩构造实际的素数层。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace GoldbachReview

open Finset

section
open Real
open scoped Classical
open LixiangAnalyticNumberTheory.SieveMethods

/-! ### Convolution -/

structure Poly where
  I : Finset ℕ
  c : ℕ → ℂ

variable {q : ℕ} {k l : ℕ} {M N : ℝ} {p r : Poly}

def Poly.eval (p : Poly) (z : Sample q) := ∑ n ∈ p.I, p.c n * phase q n z

def Poly.one : Poly := ⟨{1}, fun _ => 1⟩

def factorPair (x : ℕ × ℕ) := x.1 * x.2

def Poly.pairs (p r : Poly) (n : ℕ) := (p.I ×ˢ r.I).filter fun x => factorPair x = n

def Poly.join (p r : Poly) : Poly where
  I := (p.I ×ˢ r.I).image factorPair
  c n := ∑ x ∈ p.pairs r n, p.c x.1 * r.c x.2

/-- A product of k dyadic factors, retaining the actual modulus. -/
structure Shape (q k : ℕ) (M : ℝ) (p : Poly) : Prop where
  pos : 0 < M
  bound : ∀ n ∈ p.I, 0 < n ∧ (n : ℝ) ≤ 2^k*M ∧ n.Coprime q
  width : ∀ n ∈ p.I, ∀ m ∈ p.I, |log ((n:ℝ)/m)| ≤ k*(3/2:ℝ)

lemma Shape.unit (q : ℕ) : Shape q 0 1 Poly.one := by
  constructor <;> simp [Poly.one]

lemma Shape.dyadic (hm : 0 < M)
    (h : ∀ n ∈ p.I, M/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*M ∧ n.Coprime q) :
    Shape q 1 M p := by
  have pos (n) (hn : n ∈ p.I) : 0 < (n:ℝ) := by linarith [(h _ hn).1]
  have upper (n) (hn : n ∈ p.I) (m) (hm' : m ∈ p.I) :
      log ((n:ℝ)/m) ≤ 3/2 := by
    have t : (n:ℝ)/m ≤ 2^2 := by
      rw [div_le_iff₀ (pos _ hm')]
      linarith [(h _ hn).2.1, (h _ hm').1]
    have v := log_le_log (div_pos (pos _ hn) (pos _ hm')) t
    rw [log_pow] at v
    push_cast at v
    linarith [Real.log_two_lt_d9]
  refine ⟨hm, fun n hn => ⟨by exact_mod_cast pos _ hn, by simpa using (h n hn).2⟩, ?_⟩
  intro n hn m hm'
  have x := upper n hn m hm'
  have y := upper m hm' n hn
  rw [log_div (pos _ hn).ne' (pos _ hm').ne'] at x ⊢
  rw [log_div (pos _ hm').ne' (pos _ hn).ne'] at y
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma Shape.support (a : Shape q k M p) (hk : k ≤ 10) :
    Support q p.I (2^k*M) := by
  have h : (k:ℝ) ≤ 10 := by exact_mod_cast hk
  have m := a.pos
  exact ⟨by positivity, a.bound, fun _ hn _ ht => (a.width _ hn _ ht).trans (by linarith)⟩

lemma Shape.join (a : Shape q k M p) (b : Shape q l N r) :
    Shape q (k+l) (M*N) (p.join r) := by
  have mp := a.pos
  have np := b.pos
  refine ⟨mul_pos mp np, ?_, ?_⟩
  · intro n hn
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨ip,iu,ic⟩ := a.bound i hi
    obtain ⟨jp,ju,jc⟩ := b.bound j hj
    refine ⟨Nat.mul_pos ip jp, ?_, ic.mul_left jc⟩
    change ((i*j:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul, pow_add]
    exact (mul_le_mul iu ju (by positivity) (by positivity)).trans_eq (by ring)
  · intro n hn m hm
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hn
    obtain ⟨⟨u,v⟩,g,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp g
    have ip : 0 < (i:ℝ) := by exact_mod_cast (a.bound i hi).1
    have jp : 0 < (j:ℝ) := by exact_mod_cast (b.bound j hj).1
    have up : 0 < (u:ℝ) := by exact_mod_cast (a.bound u hu).1
    have vp : 0 < (v:ℝ) := by exact_mod_cast (b.bound v hv).1
    change |log (((i*j:ℕ):ℝ)/(↑(u*v:ℕ):ℝ))| ≤ _
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, log_mul (by positivity) (by positivity),
      Nat.cast_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add (a.width i hi u hu) (b.width j hj v hv))

lemma phase_one (z : Sample q) : phase q 1 z = 1 := by
  simp [phase, wave, e_zero]

lemma phase_mul {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (z : Sample q) :
    phase q (i*j) z = phase q i z * phase q j z := by
  simp only [phase, wave, Nat.cast_mul, map_mul, log_mul (by positivity : (i:ℝ) ≠ 0)
    (by positivity : (j:ℝ) ≠ 0), add_div, add_mul, e_add]
  ring

lemma Poly.eval_one (z : Sample q) : Poly.one.eval z = 1 := by
  simp [Poly.eval, Poly.one, phase_one]

theorem Poly.eval_join (a : Shape q k M p) (b : Shape q l N r) (z : Sample q) :
    (p.join r).eval z = p.eval z * r.eval z := by
  let f (x : ℕ × ℕ) := p.c x.1 * phase q x.1 z * (r.c x.2 * phase q x.2 z)
  have maps : ∀ x ∈ p.I ×ˢ r.I, factorPair x ∈ (p.join r).I :=
    fun _ hx => mem_image_of_mem _ hx
  unfold Poly.eval
  rw [sum_mul_sum, ← sum_product']
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to maps f)
  refine sum_congr rfl fun n _ => ?_
  change (∑ x ∈ p.pairs r n, p.c x.1 * r.c x.2) * phase q n z = _
  rw [sum_mul]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h,e⟩ := mem_filter.mp hx
  obtain ⟨i,j⟩ := mem_product.mp h
  rw [← e, factorPair, phase_mul (a.bound _ i).1 (b.bound _ j).1]
  unfold f
  ring

lemma Poly.pairCount (p r : Poly) {n : ℕ} (hn : 0 < n) :
    (p.pairs r n).card ≤ n.divisors.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨⟨x.2,(mem_filter.mp hx).2.symm⟩, hn.ne'⟩
  intro x hx y hy e
  have ex : x.1*x.2 = n := (mem_filter.mp hx).2
  have ey : y.1*y.2 = n := (mem_filter.mp hy).2
  have xp : 0 < x.1 := Nat.pos_of_ne_zero fun he => by rw [he,zero_mul] at ex; omega
  exact Prod.ext e (Nat.eq_of_mul_eq_mul_left xp (ex.trans (by rw [e,ey])))

def tau (n : ℕ) : ℝ := n.divisors.card

lemma Poly.coeff_join {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    {n : ℕ} (hn : 0 < n)
    (left : ∀ i ∈ p.I, i ∣ n → ‖p.c i‖ ≤ A)
    (right : ∀ i ∈ r.I, i ∣ n → ‖r.c i‖ ≤ B) :
    ‖(p.join r).c n‖ ≤ tau n * (A*B) := by
  calc
    _ ≤ ∑ _ ∈ p.pairs r n, A*B := by
      refine norm_sum_le_of_le _ fun x hx => ?_
      obtain ⟨h,e⟩ := mem_filter.mp hx
      obtain ⟨i,j⟩ := mem_product.mp h
      rw [norm_mul]
      exact mul_le_mul (left _ i ⟨x.2,e.symm⟩)
        (right _ j ⟨x.1,e.symm.trans (Nat.mul_comm ..)⟩) (norm_nonneg _) ha
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (p.pairCount r hn)) (mul_nonneg ha hb)

end

section
open Real
open scoped Classical
open LixiangAnalyticNumberTheory.DivisorProblems
variable {q J : ℕ} {W : Finset (Sample q)} {p : Poly} {M C : ℝ}

/-! ### ShortFourth -/

/-- The square polynomial costs the third power of one logarithm. -/
theorem squareMass (a : Shape q 1 M p) (hm : 1 ≤ M) (hc : 0 ≤ C)
    (coeff : ∀ i ∈ p.I, ‖p.c i‖ ≤ C) :
    (∑ n ∈ (p.join p).I, ‖(p.join p).c n‖^2) ≤
      4*M^2*(1+log (4*M^2))^3*C^4 := by
  let N := ⌊4*M^2⌋₊
  have t : 1 ≤ 4*M^2 := by nlinarith
  have np : 1 ≤ N := Nat.le_floor (by push_cast; exact t)
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast np
  have up : (N:ℝ) ≤ 4*M^2 := Nat.floor_le (by positivity)
  have sub : (p.join p).I ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨x,y,_⟩ := (a.join a).bound n hn
    exact mem_Icc.mpr ⟨x, Nat.le_floor (y.trans_eq (by norm_num; ring))⟩
  calc
    _ ≤ ∑ n ∈ (p.join p).I, tau n^2*C^4 := by
      refine sum_le_sum fun n hn => ?_
      have h := Poly.coeff_join (p := p) (r := p) hc hc ((a.join a).bound n hn).1
        (fun i hi _ => coeff i hi) (fun i hi _ => coeff i hi)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
    _ ≤ ∑ n ∈ Icc 1 N, tau n^2*C^4 :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := sum_card_divisors_pow_le 2 N
      norm_num only [Nat.reducePow, Nat.reduceSub] at h
      refine h.trans ?_
      have hn := Real.log_nonneg n1
      have ml := Real.log_le_log (by linarith : 0 < (N:ℝ)) up
      gcongr

/-- Fixed-modulus fourth moment for arbitrary bounded coefficients in a
    dyadic interval. It covers the short factors and the dual prefix sums. -/
theorem shortFourth [NeZero q] (a : Shape q 1 M p) (hm : 1 ≤ M)
    (hc : 0 ≤ C) (coeff : ∀ i ∈ p.I, ‖p.c i‖ ≤ C)
    (hj : 1 ≤ J) (hw : Heights W J) :
    (∑ z ∈ W, ‖p.eval z‖^4) ≤
      128*C^4*(1+log (4*M^2))^3*M^2*((q:ℝ)*J+4*M^2) := by
  have s := (a.join a).support (by decide)
  have t : (2:ℝ)^(1+1:ℕ)*(M*M) = 4*M^2 := by ring
  rw [t] at s
  calc
    _ = ∑ z ∈ W, ‖(p.join p).eval z‖^2 := by
      refine sum_congr rfl fun z _ => ?_
      rw [Poly.eval_join a a, norm_mul]
      ring
    _ ≤ _ := ordinarySampling s hj hw (p.join p).c
    _ ≤ _ := (mul_le_mul_of_nonneg_left (squareMass a hm hc coeff)
      (by positivity : (0:ℝ) ≤ 32*((q:ℝ)*J+4*M^2))).trans_eq (by ring)

/-- A non-unit coefficient contributes zero. This permits restriction to
    the unit support before taking any products. -/
def Poly.unitsOnly (p : Poly) (q : ℕ) : Poly := ⟨p.I.filter (fun i => i.Coprime q), p.c⟩

lemma Poly.eval_unitsOnly (p : Poly) (z : Sample q) : (p.unitsOnly q).eval z = p.eval z := by
  unfold Poly.eval
  change (∑ n ∈ p.I.filter (fun i => i.Coprime q), p.c n * phase q n z) = _
  refine sum_subset (filter_subset _ _) ?_
  intro n hn ne
  have hu : ¬ IsUnit (n : ZMod q) := fun h =>
    ne (mem_filter.mpr ⟨hn, (ZMod.isUnit_iff_coprime n q).mp h⟩)
  simp [phase, wave, MulChar.map_nonunit _ hu]

/-- The retained part in §5 loses at most 16 on taking fourth powers. -/
lemma removeZeroFrequency {α : Type*} {T : Finset α} {d p₀ : α → ℂ} {B : ℝ}
    (kept : ∀ z ∈ T, 2*‖p₀ z‖ ≤ ‖d z‖)
    (fourth : (∑ z ∈ T, ‖d z - p₀ z‖^4) ≤ B) :
    (∑ z ∈ T, ‖d z‖^4) ≤ 16*B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left fourth (by norm_num : (0:ℝ) ≤ 16))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  have le : ‖d z‖ ≤ 2*‖d z - p₀ z‖ := by
    linarith [norm_sub_norm_le (d z) (p₀ z), kept z hz]
  exact (pow_le_pow_left₀ (norm_nonneg _) le 4).trans_eq (by ring)

end

section
open Real
open scoped Classical
variable {ι : Type*} {q J : ℕ} {s : Finset ι} {p : ι → Poly} {m v : ι → ℝ} {C : ℝ}

/-! ### Subproducts -/

structure Factors (q : ℕ) (s : Finset ι) (p : ι → Poly) (m : ι → ℝ) (C : ℝ) : Prop where
  m1 : ∀ i ∈ s, 1 ≤ m i
  c1 : 1 ≤ C
  bounds : ∀ i ∈ s, ∀ n ∈ (p i).I, m i/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*m i
  coeff : ∀ i ∈ s, ∀ n ∈ (p i).I, ‖(p i).c n‖ ≤ C
  small : s.card ≤ 10

lemma Factors.shape (B : Factors q s p m C) {i : ι} (hi : i ∈ s) :
    Shape q 1 (m i) ((p i).unitsOnly q) := by
  apply Shape.dyadic (by linarith [B.m1 i hi])
  intro n hn
  obtain ⟨h,c⟩ := mem_filter.mp hn
  exact ⟨(B.bounds i hi n h).1, (B.bounds i hi n h).2, c⟩

lemma tau_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : tau a ≤ tau b :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hb.ne' h))

/-- Expansion of every subproduct. A safe uniform coefficient majorant
    is (C * τ(n)) ^ |a|. The empty subset produces the polynomial 1. -/
theorem Factors.expand (B : Factors q s p m C) (a : Finset ι) (ha : a ⊆ s) :
    ∃ r : Poly, Shape q a.card (∏ i ∈ a, m i) r ∧
      (∀ n ∈ r.I, ‖r.c n‖ ≤ (C*tau n)^a.card) ∧
      ∀ z : Sample q, r.eval z = ∏ i ∈ a, (p i).eval z := by
  induction a using Finset.induction_on with
  | empty =>
    refine ⟨Poly.one, by simpa using Shape.unit q, ?_, ?_⟩
    · simp [Poly.one]
    · simp [Poly.eval_one]
  | @insert i a hi ih =>
    have is := ha (mem_insert_self i a)
    have sub := Subset.trans (subset_insert i a) ha
    obtain ⟨r,sh,co,ev⟩ := ih sub
    have u := B.shape is
    refine ⟨(p i).unitsOnly q |>.join r, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hi, prod_insert hi, Nat.add_comm]
      exact u.join sh
    · intro n hn
      have np := ((u.join sh).bound n hn).1
      have cp : 0 ≤ C := by linarith [B.c1]
      have tp : 0 ≤ tau n := Nat.cast_nonneg _
      have t : ‖(((p i).unitsOnly q).join r).c n‖ ≤
          tau n * (C * (C*tau n)^a.card) := by
        refine Poly.coeff_join cp (by positivity) np ?_ ?_
        · exact fun j hj _ => B.coeff i is j (mem_filter.mp hj).1
        · intro j hj dj
          have le := tau_mono dj np
          have pos : 0 ≤ tau j := Nat.cast_nonneg _
          exact (co j hj).trans (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left le cp) _)
      rw [card_insert_of_notMem hi, pow_succ]
      exact t.trans_eq (by ring)
    · intro z
      rw [Poly.eval_join u sh, Poly.eval_unitsOnly, ev, prod_insert hi]

def cap (m : ι → ℝ) (s : Finset ι) := 2^10 * ∏ i ∈ s, m i
def price (N C T : ℝ) := 2*((Nat.log 2 ⌊N⌋₊:ℝ)+1) * (2*32*(2*((C*T)^10)^2)) * ((2:ℝ)^10)^2

theorem Factors.cap_le (B : Factors q s p m C) {a : Finset ι} (ha : a ⊆ s) :
    2^a.card * (∏ i ∈ a, m i) ≤ cap m s := by
  have ma : ∀ i ∈ s, 0 < m i := fun i hi => lt_of_lt_of_le zero_lt_one (B.m1 i hi)
  have p : 0 < ∏ i ∈ a, m i := prod_pos fun i hi => ma i (ha hi)
  unfold cap
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) ((card_le_card ha).trans B.small))
    (prod_le_prod_of_subset_of_one_le₀ ha (fun i hi => (ma i (ha hi)).le) (fun i hi _ => B.m1 i hi)) p.le (by positivity)

/-- A single divisor cutoff serves every coefficient of every subproduct. -/
theorem divisorCutoff {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ N : ℝ, 1 ≤ N →
      1 ≤ D*N^ε ∧ ∀ n : ℕ, 0 < n → (n:ℝ) ≤ N → tau n ≤ D*N^ε := by
  obtain ⟨D,hD,h⟩ :=
    LixiangAnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow he
  refine ⟨max 1 D, le_max_left .., ?_⟩
  intro N hN
  refine ⟨one_le_mul_of_one_le_of_one_le (le_max_left ..) (one_le_rpow hN he.le), ?_⟩
  intro n hn le
  exact (h n hn).trans (mul_le_mul (le_max_right ..) (rpow_le_rpow (by positivity) le he.le)
    (by positivity) (by positivity))

variable {W : Finset (Sample q)} {K T : ℝ}

theorem Factors.build (B : Factors q s p m C) (hn : W.Nonempty)
    (hj : 1 ≤ J) (hw : Heights W J) (hv : ∀ i ∈ s, 0 < v i)
    (large : ∀ i ∈ s, ∀ z ∈ W, v i ≤ ‖(p i).eval z‖)
    (t1 : 1 ≤ T) (tr : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ cap m s → tau n ≤ T)
    (kp : 3 ≤ K) (cost : price (cap m s) C T ≤ K) :
    Nonempty (Family s v m W J K) := by
  have pm : ∀ i ∈ s, 0 < m i := fun i hi => lt_of_lt_of_le zero_lt_one (B.m1 i hi)
  refine ⟨⟨hv, pm, kp, hn, hj, hw, ?_⟩⟩
  intro a ha
  apply Classical.choice
  obtain ⟨r,sh,coeff,ev⟩ := B.expand a ha
  have cnt := (card_le_card ha).trans B.small
  have le := B.cap_le ha
  have ct := one_le_mul_of_one_le_of_one_le B.c1 t1
  have cp : 0 ≤ C := by linarith [B.c1]
  have tp : 0 ≤ T := by linarith
  refine ⟨⟨r.I, r.c, (C*T)^10, 2^a.card, one_le_pow₀ (by norm_num), sh.support cnt, ?_, ?_, ?_⟩⟩
  · intro n hn'
    obtain ⟨np,nu,_⟩ := sh.bound n hn'
    have t := tr n np (nu.trans le)
    have pos : 0 ≤ tau n := Nat.cast_nonneg _
    exact (coeff n hn').trans ((pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left t cp) _).trans (pow_le_pow_right₀ ct cnt))
  · intro z hz
    change _ ≤ ‖r.eval z‖^2
    rw [ev, norm_prod, prod_div_distrib, prod_pow, div_mul_cancel₀ _ sh.pos.ne']
    exact pow_le_pow_left₀ (prod_nonneg fun i hi => (hv i (ha hi)).le)
      (Finset.prod_le_prod₀ (fun i hi => (hv i (ha hi)).le) (fun i hi => large i (ha hi) z hz)) _
  · refine le_trans ?_ cost
    have lt := Nat.log_mono_right (b := 2) (Nat.floor_mono le)
    have two : (2:ℝ)^a.card ≤ 2^10 := pow_le_pow_right₀ (by norm_num) cnt
    unfold price
    gcongr

end

section
open Real
open scoped Classical
open Filter

/-! ### Allowance -/

/-- Uniform numerical bounds shared by every box at scale X. -/
structure Allowance (X A : ℝ) : Prop where
  scale : 1 < X
  big : 2^30 ≤ A
  budget : 1024*A ≤ X
  logs : 16*(1+log X) ≤ A
  divisors : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ X^2 → tau n ≤ A

variable {X A C N : ℝ}

/-- No unquantified subpower estimate is needed for the divisor cutoff. -/
theorem eventuallyAllowance {δ : ℝ} (hd : 0 < δ) (du : δ ≤ 1/2) :
    ∀ᶠ X : ℝ in atTop, Allowance X (X^δ) := by
  obtain ⟨D,_,hD⟩ := divisorCutoff (by linarith : 0 < δ/4)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (2^30:ℝ)),
    (tendsto_rpow_atTop (by linarith : 0 < 1-δ)).eventually (eventually_ge_atTop (1024:ℝ)),
    (tendsto_rpow_atTop (by linarith : 0 < δ/2)).eventually (eventually_ge_atTop D),
    (isLittleO_log_rpow_atTop hd).bound (show (0:ℝ)<1/32 by norm_num)]
    with X x a b d c
  have xp : 0 < X := by linarith
  change 2^30 ≤ X^δ at a
  change 1024 ≤ X^(1-δ) at b
  change D ≤ X^(δ/2) at d
  simp only [Real.norm_eq_abs, abs_of_pos (log_pos x), abs_of_pos (rpow_pos_of_pos xp δ)] at c
  refine ⟨x, a, ?_, by linarith, ?_⟩
  · calc
      _ ≤ X^(1-δ)*X^δ := mul_le_mul_of_nonneg_right b (by positivity)
      _ = X := by rw [← rpow_add xp, sub_add_cancel, rpow_one]
  · intro n hn hu
    have H := (hD (X^2) (by nlinarith)).2 n hn hu
    refine H.trans ?_
    calc
      _ ≤ X^(δ/2)*(X^2)^(δ/4) := mul_le_mul_of_nonneg_right d (by positivity)
      _ = X^δ := by
        rw [← rpow_natCast_mul xp.le, ← rpow_add xp]
        push_cast
        congr 1
        ring

lemma Allowance.one (b : Allowance X A) : 1 ≤ A := by linarith [b.big]

/-- Unlike Allowance, these bounds can all hold for a fixed power of
    1 + log X. A single fourth moment needs no pointwise divisor bound. -/
structure LogBudget (X A : ℝ) : Prop where
  scale : 1 < X
  big : 2^30 ≤ A
  logs : 16*(1+log X) ≤ A

lemma Allowance.logsOnly (b : Allowance X A) : LogBudget X A := ⟨b.scale,b.big,b.logs⟩

lemma LogBudget.one (b : LogBudget X A) : 1 ≤ A := by linarith [b.big]

lemma LogBudget.levels (b : LogBudget X A) (n1 : 1 ≤ N) (nu : N ≤ X^2) :
    (Nat.log 2 ⌊N⌋₊:ℝ)+1 ≤ A := by
  have hp := (Nat.one_le_floor_iff N).mpr n1
  have g : (2:ℝ)^Nat.log 2 ⌊N⌋₊ ≤ X^2 := by
    refine le_trans ?_ ((Nat.floor_le (by linarith : 0 ≤ N)).trans nu)
    exact_mod_cast Nat.pow_log_le_self 2 (show ⌊N⌋₊ ≠ 0 by omega)
  have t := log_le_log (by positivity) g
  rw [log_pow, log_pow] at t
  push_cast at t
  have nt : 0 ≤ (Nat.log 2 ⌊N⌋₊:ℝ) := Nat.cast_nonneg _
  nlinarith [log_two_gt_d9, b.logs, log_pos b.scale]

lemma LogBudget.logSquare (b : LogBudget X A) {M : ℝ} (m : 1 ≤ M) (u : M ≤ X^2) :
    1+log (4*M^2) ≤ A := by
  have l := log_le_log (by linarith : 0 < M) u
  rw [log_pow] at l
  rw [log_mul (by norm_num) (by positivity), log_pow]
  push_cast at l ⊢
  linarith [b.logs, log_pos b.scale, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

lemma Allowance.price_le (b : Allowance X A) (n1 : 1 ≤ N) (nu : N ≤ X^2)
    (cp : 0 ≤ C) (cu : C ≤ A) : price N C A ≤ A^100 := by
  have a : 0 < A := by linarith [b.one]
  have h := b.logsOnly.levels n1 nu
  calc
    _ = 2^28 * ((Nat.log 2 ⌊N⌋₊:ℝ)+1) * (C*A)^20 := by unfold price; ring
    _ ≤ A*A*(A*A)^20 := by
      have c : (2:ℝ)^28 ≤ A := by linarith [b.big]
      exact mul_le_mul (mul_le_mul c h (by positivity) a.le)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right cu a.le) 20)
        (by positivity) (by positivity)
    _ = A^42 := by ring
    _ ≤ _ := pow_le_pow_right₀ b.one (by decide)

variable {ι : Type*} {s : Finset ι} {p : ι → Poly} {m : ι → ℝ} {q : ℕ}

lemma Factors.size (f : Factors q s p m C) (b : Allowance X A)
    (w : (∏ i ∈ s, m i) ≤ A*X) :
    1 ≤ cap m s ∧ cap m s ≤ X^2 ∧ ∀ i ∈ s, m i ≤ X^2 := by
  have xp : 0 < X := by linarith [b.scale]
  have u : cap m s ≤ X^2 := by
    calc
      _ ≤ 2^10*(A*X) := mul_le_mul_of_nonneg_left w (by norm_num)
      _ = 1024*A*X := by ring
      _ ≤ X^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right b.budget xp.le
  have t := f.cap_le (empty_subset s)
  refine ⟨by simpa using t, u, ?_⟩
  intro i hi
  have v := (f.cap_le (singleton_subset_iff.mpr hi)).trans u
  simp only [card_singleton, pow_one, prod_singleton] at v
  linarith [f.m1 i hi]

end

section
open Real
open scoped Classical

/-! ### RawLayer -/

variable {ι : Type*} {q J : ℕ} {s : Finset ι} {p : ι → Poly} {m v : ι → ℝ}
  {C X A h : ℝ} {W : Finset (Sample q)}

/-- Inputs before expansion, with no subproduct or moment estimates. -/
structure LayerInput (s : Finset ι) (v m : ι → ℝ) (p : ι → Poly) (W : Finset (Sample q))
    (J : ℕ) (C X A h : ℝ) : Prop where
  factors : Factors q s p m C
  coeff : C ≤ A
  ne : W.Nonempty
  j1 : 1 ≤ J
  heights : Heights W J
  vpos : ∀ i ∈ s, 0 < v i
  large : ∀ i ∈ s, ∀ z ∈ W, v i ≤ ‖(p i).eval z‖
  prod : (∏ i ∈ s, m i) ≤ A*X
  height : (q:ℝ)*J ≤ X^(1/2:ℝ)*A
  pos : 0 < h
  bandLo : h ≤ (q:ℝ)*J
  bandHi : (q:ℝ)*J ≤ h*A

structure Raw (s : Finset ι) (v m : ι → ℝ) (p : ι → Poly) (W : Finset (Sample q))
    (J : ℕ) (C X A h : ℝ) : Prop extends LayerInput s v m p W J C X A h where
  budget : Allowance X A

/-- Only factors beyond the range of the elementary fourth moment need
    further analysis. The hypothesis is vacuous when all factors are short. -/
def LongBound (s : Finset ι) (m : ι → ℝ) (p : ι → Poly) (W : Finset (Sample q))
    (J : ℕ) (X A : ℝ) : Prop :=
  ∀ i ∈ s, A*((q:ℝ)*J+X^(2/5:ℝ)) < m i^2 →
    (∑ z ∈ W, ‖(p i).eval z‖^4) ≤ A^10 * m i^2 * ((q:ℝ)*J+X^(2/5:ℝ))

lemma Allowance.toK (b : Allowance X A) : A ≤ A^100 := by
  simpa using (pow_le_pow_right₀ b.one (show 1 ≤ 100 by decide))

theorem Raw.family (b : Raw s v m p W J C X A h) :
    Nonempty (Family s v m W J (A^100)) := by
  obtain ⟨n1, nu,_⟩ := b.factors.size b.budget b.prod
  exact b.factors.build b.ne b.j1 b.heights b.vpos b.large b.budget.one
    (fun n hn hu => b.budget.divisors n hn (hu.trans nu))
    (by linarith [b.budget.big,b.budget.toK])
    (b.budget.price_le n1 nu (by linarith [b.factors.c1]) b.coeff)

variable [NeZero q]

/-- A short factor needs neither Poisson summation nor any smoothness. -/
theorem Factors.short (f : Factors q s p m C) (a : LogBudget X A) (c : C ≤ A)
    (hj : 1 ≤ J) (hw : Heights W J) {i : ι} (hi : i ∈ s) (u : m i ≤ X^2)
    (small : m i^2 ≤ A*((q:ℝ)*J+X^(2/5:ℝ))) :
    (∑ z ∈ W, ‖(p i).eval z‖^4) ≤ A^10 * m i^2 * ((q:ℝ)*J+X^(2/5:ℝ)) := by
  let G := (q:ℝ)*J+X^(2/5:ℝ)
  have m1 := f.m1 i hi
  have mp : 0 < m i := by linarith
  have cp : 0 ≤ C := by linarith [f.c1]
  have ap : 0 < A := by linarith [a.big]
  have xp : 0 < X := by linarith [a.scale]
  have gp : 0 < G := by unfold G; positivity
  have one := a.one
  have lg := a.logSquare m1 u
  have z0 : 0 ≤ 1+log (4*m i^2) := by
    have := log_nonneg (show 1 ≤ 4*m i^2 by nlinarith)
    linarith
  have le : (q:ℝ)*J+4*m i^2 ≤ 5*A*G := by
    have low : (q:ℝ)*J ≤ G := le_add_of_nonneg_right (by positivity)
    have t : G ≤ A*G := le_mul_of_one_le_left gp.le one
    change m i^2 ≤ A*G at small
    linarith
  have r := shortFourth (f.shape hi) m1 cp (fun n hn => f.coeff i hi n (mem_filter.mp hn).1)
    hj hw
  simp only [Poly.eval_unitsOnly] at r
  refine r.trans ?_
  calc
    _ ≤ 128*A^4*A^3*m i^2*(5*A*G) := by gcongr
    _ = 640*A^8*m i^2*G := by ring
    _ ≤ A^2*A^8*m i^2*G := by
      have : 640 ≤ A^2 := by nlinarith [a.big]
      gcongr
    _ = A^10*m i^2*G := by ring

theorem Raw.short (b : Raw s v m p W J C X A h) {i : ι} (hi : i ∈ s)
    (small : m i^2 ≤ A*((q:ℝ)*J+X^(2/5:ℝ))) :
    (∑ z ∈ W, ‖(p i).eval z‖^4) ≤ A^10 * m i^2 * ((q:ℝ)*J+X^(2/5:ℝ)) := by
  exact b.factors.short b.budget.logsOnly b.coeff b.j1 b.heights hi
    ((b.factors.size b.budget b.prod).2.2 i hi) small

theorem Raw.fourth (b : Raw s v m p W J C X A h) (long : LongBound s m p W J X A)
    {G : ℝ} (gp : 0 < G) (upper : (q:ℝ)*J ≤ A*G) (extra : X^(2/5:ℝ) ≤ G) :
    Fourth W s m (fun i z => (p i).eval z) (A^100) G := by
  have a := b.budget
  have ap : 0 < A := by linarith [a.big]
  have le : (q:ℝ)*J+X^(2/5:ℝ) ≤ 2*A*G := by
    linarith [le_mul_of_one_le_left gp.le a.one]
  intro i hi
  have h : (∑ z ∈ W, ‖(p i).eval z‖^4) ≤ A^10*m i^2*((q:ℝ)*J+X^(2/5:ℝ)) := by
    rcases le_or_gt (m i^2) (A*((q:ℝ)*J+X^(2/5:ℝ))) with t|t
    · exact b.short hi t
    · exact long i hi t
  refine h.trans ?_
  calc
    _ ≤ A^10*m i^2*(2*A*G) := mul_le_mul_of_nonneg_left le (by positivity)
    _ = 2*A^11*m i^2*G := by ring
    _ ≤ A*A^11*m i^2*G := by
      have : 2 ≤ A := by linarith [a.big]
      gcongr
    _ = A^12*m i^2*G := by ring
    _ ≤ A^200*m i^2*G := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ a.one (show 12 ≤ 200 by decide)) (sq_nonneg _)) gp.le
    _ = (A^100)^2*m i^2*G := by rw [← pow_mul]

theorem Raw.fourthAt (b : Raw s v m p W J C X A h) (long : LongBound s m p W J X A)
    {t : ℝ} (ex : 2/5 ≤ t) (high : (q:ℝ)*J ≤ X^t*A) :
    Fourth W s m (fun i z => (p i).eval z) (A^100) (X^t*A^100) := by
  have a := b.budget
  have ap : 0 < A := by linarith [a.big]
  have xp : 0 < X := by linarith [a.scale]
  have hh := rpow_le_rpow_of_exponent_le a.scale.le ex
  have t1 : 1 ≤ A^100 := a.one.trans a.toK
  refine b.fourth long (by positivity) ?_ (hh.trans (le_mul_of_one_le_right (by positivity) t1))
  rw [mul_comm A]
  exact high.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) t1) ap.le)

theorem Raw.box (b : Raw s v m p W J C X A h) (long : LongBound s m p W J X A) :
    Nonempty (Box s v m (fun i z => (p i).eval z) W J (A^100) X h) := by
  have a := b.budget
  have xp : 0 < X := by linarith [a.scale]
  obtain ⟨f⟩ := b.family
  refine ⟨⟨f,b.large,a.scale,b.pos,?_,?_,?_,b.fourthAt long (by norm_num) b.height⟩⟩
  · rw [mul_comm X]
    exact b.prod.trans (mul_le_mul_of_nonneg_right a.toK xp.le)
  · exact b.height.trans (mul_le_mul_of_nonneg_left a.toK (by positivity))
  · exact b.bandHi.trans (mul_le_mul_of_nonneg_left a.toK b.pos.le)

end

section
open Real
open scoped Classical
open Filter

/-! ### LayerEndpoints -/

variable {ι : Type*} {q J : ℕ} [NeZero q] {s : Finset ι} {p : ι → Poly}
  {m v : ι → ℝ} {C X A h θ ν : ℝ} {W : Finset (Sample q)}

def layerSaving (s : Finset ι) (v m : ι → ℝ) (W : Finset (Sample q))
    (X h θ ν σ : ℝ) :=
  saving s (fun i => v i^2/m i) (radius W) h (X^2/(∏ i ∈ s, v i)^2) X θ ν σ

theorem Raw.improved (b : Raw s v m p W J C X A h) (long : LongBound s m p W J X A)
    (t : θ < ν) (n : ν < 1/2)
    (margin : 12*log (A^100) ≤ (ν-θ)*log X)
    (gap : 20*log (A^100) ≤ (1-2*ν)*log X) (loss : 4*log (A^100) ≤ 3*log X/64) :
    layerSaving s v m W X h θ ν (min (3/64) (1-2*ν)/2) := by
  obtain ⟨bx⟩ := b.box long
  have a := b.budget.one
  refine (bx.improved t n ?_ ?_ margin gap loss).2.2
  · intro ht
    exact b.fourthAt long le_rfl
      (b.bandHi.trans (mul_le_mul_of_nonneg_right ht.le (by linarith)))
  · intro ht
    have hp := b.pos.trans_le b.bandLo
    exact b.fourth long hp (le_mul_of_one_le_left hp.le a) (ht.trans b.bandLo)

/-- Uniformity in the dyadic box, modulus and sample set at a given X. -/
def allLayers (ι : Type*) (X δ θ ν σ : ℝ) : Prop :=
  ∀ {q J : ℕ} [NeZero q] {s : Finset ι} {p : ι → Poly} {m v : ι → ℝ}
    {C h : ℝ} {W : Finset (Sample q)},
    LayerInput s v m p W J C X (X^δ) h →
    LongBound s m p W J X (X^δ) → layerSaving s v m W X h θ ν σ

/-- The exponent budget can depend on the fixed level θ, but never on
    the modulus, the layer or the factorisation. -/
theorem improvedEventually (ι : Type*) (ht : θ < 1/2) :
    ∃ ν δ σ : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ 0 < δ ∧ 0 < σ ∧
      σ = min (3/64) (1-2*ν)/2 ∧ δ ≤ 1/2 ∧
      ∀ᶠ X : ℝ in atTop, allLayers ι X δ θ ν σ := by
  obtain ⟨ν,σ,t,n,e,sp⟩ := chooseLevel ht
  have v := (le_max_left θ (2/5)).trans_lt t
  let δ := min (1/1000000) (min ((ν-θ)/1200) ((1-2*ν)/2000))
  have dp : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have d₁ : δ ≤ 1/1000000 := min_le_left ..
  have d₂ : δ ≤ (ν-θ)/1200 := (min_le_right ..).trans (min_le_left ..)
  have d₃ : δ ≤ (1-2*ν)/2000 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨ν,δ,σ,t,n,dp,sp,e,by linarith,?_⟩
  filter_upwards [eventuallyAllowance dp (by linarith)] with X b
  intro q J inst s p m w C h W input long
  have r : Raw s w m p W J C X (X^δ) h := ⟨input,b⟩
  rw [e]
  have xp := log_pos b.scale
  have g : log ((X^δ)^100) = 100*(δ*log X) := by
    rw [log_pow,log_rpow (by linarith [b.scale])]
    push_cast
    rfl
  apply r.improved long v n
  · rw [g]; linarith [mul_le_mul_of_nonneg_right d₂ xp.le]
  · rw [g]; linarith [mul_le_mul_of_nonneg_right d₃ xp.le]
  · rw [g]; linarith [mul_le_mul_of_nonneg_right d₁ xp.le]

end

section
open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-! ### PrimeIdentity -/

def cutMu (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then (μ n : ℝ) else 0, by simp⟩

def remainderMu (U : ℕ) : ArithmeticFunction ℝ :=
  1 - cutMu U * (ζ : ArithmeticFunction ℝ)

lemma remainder_zero (U n : ℕ) (hn : n ≤ U) : remainderMu U n = 0 := by
  have h : (cutMu U * (ζ : ArithmeticFunction ℝ)) n = (1 : ArithmeticFunction ℝ) n := by
    rw [← coe_moebius_mul_coe_zeta, coe_mul_zeta_apply, coe_mul_zeta_apply]
    refine sum_congr rfl fun i hi => ?_
    change (if i ≤ U then (μ i : ℝ) else 0) = (μ i : ℝ)
    exact ite_eq_left (le_trans (Nat.divisor_le hi) hn)
  change (1 : ArithmeticFunction ℝ) n - (cutMu U * (ζ : ArithmeticFunction ℝ)) n = 0
  exact sub_eq_zero.mpr h.symm

lemma convolution_gap {f g : ArithmeticFunction ℝ} {A B n : ℕ}
    (hf : ∀ i < A, f i = 0) (hg : ∀ i < B, g i = 0)
    (hn : n < A*B) : (f*g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx => ?_
  have e := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rcases lt_or_ge x.1 A with u|u
  · rw [hf _ u, zero_mul]
  have v : x.2 < B := by
    by_contra! h
    exact (not_le.mpr hn) ((Nat.mul_le_mul u h).trans_eq e)
  rw [hg _ v, mul_zero]

lemma remainder_power (U r : ℕ) (f : ArithmeticFunction ℝ) :
    ∀ n < (U+1)^r, ((remainderMu U)^r * f) n = 0 := by
  induction r with
  | zero =>
    intro n hn
    rw [pow_zero, one_mul]
    rw [pow_zero] at hn
    have e : n = 0 := by omega
    simp [e]
  | succ r ih =>
    intro n hn
    rw [pow_succ', mul_assoc]
    rw [pow_succ'] at hn
    exact convolution_gap (fun i hi => remainder_zero U i (Nat.le_of_lt_succ hi)) ih hn

/-- The five alternating convolution terms in §3. The integer constants
    act at the identity of the Dirichlet convolution ring. -/
def fiveTerms (U : ℕ) : ArithmeticFunction ℝ :=
  let m := cutMu U
  let z : ArithmeticFunction ℝ := ζ
  (5*m - 10*m^2*z + 10*m^3*z^2 - 5*m^4*z^3 + m^5*z^4) * ArithmeticFunction.log

theorem fiveTerms_exact (U : ℕ) :
    fiveTerms U + (remainderMu U)^5 * ArithmeticFunction.vonMangoldt = ArithmeticFunction.vonMangoldt := by
  unfold fiveTerms remainderMu
  rw [← zeta_mul_vonMangoldt]
  ring

theorem truncatedIdentity {U n : ℕ} (hn : n < (U+1)^5) :
    ArithmeticFunction.vonMangoldt n = fiveTerms U n := by
  have e := DFunLike.congr_fun (fiveTerms_exact U) n
  rw [_root_.add_apply, remainder_power U 5 ArithmeticFunction.vonMangoldt n hn, add_zero] at e
  exact e.symm

/-- The real cutoff in the manuscript, including equality at 3X. -/
theorem heathBrownFive {X : ℝ} (hx : 0 < X) {n : ℕ} (hn : (n:ℝ) ≤ 3*X) :
    ArithmeticFunction.vonMangoldt n = fiveTerms ⌊(3*X)^(1/5:ℝ)⌋₊ n := by
  let u := (3*X)^(1/5:ℝ)
  have eu : u^5 = 3*X := by
    unfold u
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hu : u < (⌊u⌋₊:ℝ)+1 := Nat.lt_floor_add_one u
  have t : (n:ℝ) < ((⌊u⌋₊:ℝ)+1)^5 := by
    rw [← eu] at hn
    exact hn.trans_lt (pow_lt_pow_left₀ hu (by unfold u; positivity) (by decide))
  apply truncatedIdentity
  exact_mod_cast t

end

section
open Real
open scoped Classical
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-! ### DyadicIdentity -/

/-- The algebraic partition only uses the two plateaux. -/
structure Cutoff where
  g : ℝ → ℝ
  low : ∀ x ≤ 1, g x = 1
  high : ∀ x, 2 ≤ x → g x = 0
  bounds : ∀ x, 0 ≤ g x ∧ g x ≤ 1

def Cutoff.weight (c : Cutoff) (j n : ℕ) :=
  c.g (n / (2:ℝ)^j) - c.g (2*n / (2:ℝ)^j)

lemma Cutoff.telescope (c : Cutoff) (j n : ℕ) :
    (∑ k ∈ range (j+1), c.weight k n) = c.g (n/(2:ℝ)^j) - c.g (2*n) := by
  induction j with
  | zero => simp [Cutoff.weight]
  | succ j ih =>
    have e : 2*n/(2:ℝ)^(j+1) = n/(2:ℝ)^j := by rw [pow_succ]; field_simp
    rw [sum_range_succ, ih, Cutoff.weight, e]
    ring

lemma Cutoff.support (c : Cutoff) {j n : ℕ} (h : c.weight j n ≠ 0) :
    (2:ℝ)^j/2 ≤ n ∧ (n:ℝ) ≤ 2*2^j := by
  have p : (0:ℝ) < 2^j := by positivity
  constructor
  · by_contra! t
    apply h
    rw [Cutoff.weight, c.low _ ((div_le_iff₀ p).mpr (by linarith)),
      c.low _ ((div_le_iff₀ p).mpr (by linarith)), sub_self]
  · by_contra! t
    apply h
    rw [Cutoff.weight, c.high _ ((le_div_iff₀ p).mpr (by linarith)),
      c.high _ ((le_div_iff₀ p).mpr (by linarith)), sub_self]

lemma Cutoff.abs_le (c : Cutoff) (j n : ℕ) : |c.weight j n| ≤ 1 := by
  unfold weight
  obtain ⟨a,b⟩ := c.bounds (n/(2:ℝ)^j)
  obtain ⟨d,e⟩ := c.bounds (2*n/(2:ℝ)^j)
  exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩

def Cutoff.piece (c : Cutoff) (f : ArithmeticFunction ℝ) (j : ℕ) :
    ArithmeticFunction ℝ := ⟨fun n => c.weight j n * f n, by simp⟩

def Cutoff.total (c : Cutoff) (L : ℕ) (f : ArithmeticFunction ℝ) :=
  ∑ j ∈ range (L+1), c.piece f j

def Below (L : ℕ) (f g : ArithmeticFunction ℝ) := ∀ n ≤ 2^L, f n = g n

lemma Cutoff.recover (c : Cutoff) (L : ℕ) (f : ArithmeticFunction ℝ) :
    Below L (c.total L f) f := by
  intro n hn
  by_cases z : n = 0
  · simp [z]
  have u : (n:ℝ) ≤ 2^L := by exact_mod_cast hn
  have v : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [Cutoff.total, _root_.sum_apply]
  change (∑ i ∈ range (L+1), c.weight i n * f n) = _
  rw [← sum_mul, c.telescope, c.low _ ((div_le_iff₀ (by positivity)).mpr (by simpa using u)),
    c.high _ (by linarith), sub_zero, one_mul]

variable {L : ℕ} {f g a b : ArithmeticFunction ℝ}
lemma Below.times (h : Below L f g) (k : Below L a b) : Below L (f*a) (g*b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨e,p⟩ := Nat.mem_divisorsAntidiagonal.mp hz
  have x : z.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero p) ⟨z.2,e.symm⟩
  have y : z.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero p) ⟨z.1,e.symm.trans (Nat.mul_comm ..)⟩
  rw [h _ (x.trans hn), k _ (y.trans hn)]

lemma Below.plus (h : Below L f g) (k : Below L a b) : Below L (f+a) (g+b) :=
  fun n hn => congrArg₂ (· + ·) (h n hn) (k n hn)
lemma Below.minus (h : Below L f g) (k : Below L a b) : Below L (f-a) (g-b) :=
  fun n hn => congrArg₂ (· - ·) (h n hn) (k n hn)
lemma Below.self (L : ℕ) (a : ArithmeticFunction ℝ) : Below L a a := fun _ _ => rfl

lemma Below.power (h : Below L f g) (k : ℕ) : Below L (f^k) (g^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact Below.self _ _
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.times h

def Cutoff.expansion (c : Cutoff) (L U : ℕ) : ArithmeticFunction ℝ :=
  let m := c.total L (cutMu U)
  let z := c.total L (ζ : ArithmeticFunction ℝ)
  (5*m - 10*m^2*z + 10*m^3*z^2 - 5*m^4*z^3 + m^5*z^4) * c.total L ArithmeticFunction.log

theorem Cutoff.dyadicIdentity (c : Cutoff) {X : ℝ} (hx : 0 < X) {n : ℕ}
    (hn : (n:ℝ) ≤ 3*X) (hl : 3*X ≤ (2:ℝ)^L) :
    ArithmeticFunction.vonMangoldt n = c.expansion L ⌊(3*X)^(1/5:ℝ)⌋₊ n := by
  let U := ⌊(3*X)^(1/5:ℝ)⌋₊
  have m := c.recover L (cutMu U)
  have z := c.recover L (ζ : ArithmeticFunction ℝ)
  have t₁ := (Below.self L 5).times m
  have t₂ := ((Below.self L 10).times (m.power 2)).times z
  have t₃ := ((Below.self L 10).times (m.power 3)).times (z.power 2)
  have t₄ := ((Below.self L 5).times (m.power 4)).times (z.power 3)
  have t₅ := (m.power 5).times (z.power 4)
  have e : Below L (c.expansion L U) (fiveTerms U) :=
    ((((t₁.minus t₂).plus t₃).minus t₄).plus t₅).times (c.recover L ArithmeticFunction.log)
  exact (heathBrownFive hx hn).trans (e n (by exact_mod_cast hn.trans hl)).symm

end

section
open Real
open scoped Classical
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-! ### PrimeFactors -/

def Cutoff.packet (c : Cutoff) (f : ArithmeticFunction ℝ) (j : ℕ) : Poly where
  I := (Icc 1 (2*2^j)).filter (fun n => c.piece f j n ≠ 0)
  c n := ↑(c.piece f j n)

variable {c : Cutoff} {f : ArithmeticFunction ℝ} {j n U : ℕ}

lemma Cutoff.active (hn : n ∈ (c.packet f j).I) :
    c.weight j n ≠ 0 ∧ f n ≠ 0 := by
  have h : c.weight j n * f n ≠ 0 := (mem_filter.mp hn).2
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

theorem Cutoff.packet_exact (c : Cutoff) (f : ArithmeticFunction ℝ) (j n : ℕ) :
    (if n ∈ (c.packet f j).I then (c.packet f j).c n else 0) = ↑(c.piece f j n) := by
  split
  · rfl
  · rename_i h
    have z : c.piece f j n = 0 := by
      by_contra ne
      have nz : n ≠ 0 := by intro e; simp [e] at ne
      have w : c.weight j n ≠ 0 := left_ne_zero_of_mul (show c.weight j n * f n ≠ 0 from ne)
      have le : n ≤ 2*2^j := by exact_mod_cast (c.support w).2
      exact h (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero nz,le⟩,ne⟩)
    simp [z]

lemma Cutoff.packet_bound (c : Cutoff) (f : ArithmeticFunction ℝ) (j n : ℕ) :
    ‖(c.packet f j).c n‖ ≤ |f n| := by
  change ‖((c.weight j n * f n : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (c.abs_le j n)

lemma cutMu_le_one (U n : ℕ) : |cutMu U n| ≤ 1 := by
  change |if n ≤ U then (μ n : ℝ) else 0| ≤ 1
  split
  · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  · norm_num

lemma Cutoff.mu_small (hn : n ∈ (c.packet (cutMu U) j).I) :
    (2:ℝ)^j ≤ 2*U := by
  obtain ⟨w,a⟩ := Cutoff.active hn
  have un : n ≤ U := by
    by_contra t
    apply a
    simp [cutMu,t]
  have h : (n:ℝ) ≤ U := by exact_mod_cast un
  linarith [(c.support w).1]

/-- The three input types of the five-term expansion have a common
    coefficient bound on the actual support of the box. -/
def InputKind (U : ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  f = cutMu U ∨ f = (ζ : ArithmeticFunction ℝ) ∨ f = ArithmeticFunction.log

theorem inputFactors {ι : Type*} {s : Finset ι} {f : ι → ArithmeticFunction ℝ}
    {k : ι → ℕ} {X A : ℝ} (q : ℕ) (c : Cutoff) (a : LogBudget X A)
    (size : s.card ≤ 10) (kind : ∀ i ∈ s, InputKind U (f i))
    (bound : ∀ i ∈ s, (2:ℝ)^(k i) ≤ X^2) :
    Factors q s (fun i => c.packet (f i) (k i)) (fun i => (2:ℝ)^(k i)) (1+2*log X) := by
  have x := log_pos a.scale
  refine ⟨fun _ _ => one_le_pow₀ (by norm_num), by linarith, ?_, ?_, size⟩
  · exact fun _ _ _ hn => c.support (Cutoff.active hn).1
  intro i hi n hn
  have h := c.support (Cutoff.active hn).1
  have np : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) h.1
  refine (c.packet_bound (f i) (k i) n).trans ?_
  rcases kind i hi with e|e|e
  · rw [e]; linarith [cutMu_le_one U n]
  · have nz : n ≠ 0 := by exact_mod_cast np.ne'
    rw [e, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne nz]
    norm_num; linarith
  · rw [e, ArithmeticFunction.log_apply, abs_of_nonneg (log_natCast_nonneg n)]
    have t := log_le_log np (h.2.trans (mul_le_mul_of_nonneg_left (bound i hi)
      (by norm_num : (0:ℝ) ≤ 2)))
    rw [log_mul (by norm_num) (by have xp := a.scale; positivity), log_pow] at t
    push_cast at t
    linarith [log_two_lt_d9]

/-- A nonzero layer cannot put a truncated Möbius factor into the long case. -/
theorem mu_is_short {q J : ℕ} {X A : ℝ} (a : LogBudget X A)
    {z : Sample q} (nz : (c.packet (cutMu ⌊(3*X)^(1/5:ℝ)⌋₊) j).eval z ≠ 0) :
    ((2:ℝ)^j)^2 ≤ A*((q:ℝ)*J+X^(2/5:ℝ)) := by
  have xp : 0 < X := by linarith [a.scale]
  let p := c.packet (cutMu ⌊(3*X)^(1/5:ℝ)⌋₊) j
  have ne : p.I.Nonempty := by
    by_contra h
    have e := not_nonempty_iff_eq_empty.mp h
    apply nz
    change p.eval z = 0
    simp [Poly.eval,e]
  obtain ⟨n,hn⟩ := ne
  have t := Cutoff.mu_small hn
  have b : (2:ℝ)^j ≤ 2*(3*X)^(1/5:ℝ) :=
    t.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  have ab : 12 ≤ A := by linarith [a.big]
  calc
    _ ≤ (2*(3*X)^(1/5:ℝ))^2 := pow_le_pow_left₀ (by positivity) b 2
    _ = 4*(3:ℝ)^(2/5:ℝ)*X^(2/5:ℝ) := by
      rw [mul_pow, ← rpow_mul_natCast (by positivity)]
      norm_num
      rw [mul_rpow (by norm_num) xp.le]
      ring
    _ ≤ 12*X^(2/5:ℝ) := by
      have r : (3:ℝ)^(2/5:ℝ) ≤ 3 := by
        simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
          (by norm_num : (2/5:ℝ) ≤ 1)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := mul_le_mul ab (le_add_of_nonneg_left (by positivity)) (by positivity) (by linarith)

end

section
open Real
open scoped Classical
open Filter
open scoped ArithmeticFunction.zeta

/-! ### PrimeLayer -/

variable {ι : Type*} {q J : ℕ} {W : Finset (Sample q)} {s : Finset ι}
  {v : ι → ℝ} {k : ι → ℕ} {f : ι → ArithmeticFunction ℝ} {c : Cutoff}
  {X h A : ℝ}

def lengths (k : ι → ℕ) (i : ι) : ℝ := 2^(k i)
def packets (c : Cutoff) (f : ι → ArithmeticFunction ℝ) (k : ι → ℕ) (i : ι) :=
  c.packet (f i) (k i)

structure PrimeLayer (s : Finset ι) (v : ι → ℝ) (k : ι → ℕ)
    (f : ι → ArithmeticFunction ℝ) (c : Cutoff) (W : Finset (Sample q))
    (J : ℕ) (X A h : ℝ) : Prop where
  small : s.card ≤ 10
  kind : ∀ i ∈ s, InputKind ⌊(3*X)^(1/5:ℝ)⌋₊ (f i)
  ne : W.Nonempty
  j1 : 1 ≤ J
  heights : Heights W J
  vpos : ∀ i ∈ s, 0 < v i
  large : ∀ i ∈ s, ∀ z ∈ W, v i ≤ ‖(packets c f k i).eval z‖
  prod : (∏ i ∈ s, lengths k i) ≤ A*X
  height : (q:ℝ)*J ≤ X^(1/2:ℝ)*A
  pos : 0 < h
  bandLo : h ≤ (q:ℝ)*J
  bandHi : (q:ℝ)*J ≤ h*A

/-- The remaining analytic input is restricted to smooth, long factors.
    The exceptional samples that violate the first inequality are handled
    separately in the manuscript. -/
def SmoothMoment (s : Finset ι) (k : ι → ℕ) (f : ι → ArithmeticFunction ℝ)
    (c : Cutoff) (W : Finset (Sample q)) (J : ℕ) (X A : ℝ) : Prop :=
  ∀ i ∈ s, (f i = (ζ : ArithmeticFunction ℝ) ∨ f i = ArithmeticFunction.log) →
    A*((q:ℝ)*J+X^(2/5:ℝ)) < (lengths k i)^2 →
    ∃ P₀ : Sample q → ℂ,
      (∀ z ∈ W, 2*‖P₀ z‖ ≤ ‖(packets c f k i).eval z‖) ∧
      (∑ z ∈ W, ‖(packets c f k i).eval z - P₀ z‖^4) ≤
        A^10 * (lengths k i)^2 * ((q:ℝ)*J+X^(2/5:ℝ)) / 16

lemma PrimeLayer.inputLogs (r : PrimeLayer s v k f c W J X A h) (a : LogBudget X A)
    (small : A ≤ X) :
    LayerInput s v (lengths k) (packets c f k) W J (1+2*log X) X A h := by
  have one (i : ι) : 1 ≤ lengths k i := one_le_pow₀ (by norm_num)
  have size : ∀ i ∈ s, (2:ℝ)^(k i) ≤ X^2 := by
    intro i hi
    have t : lengths k i ≤ ∏ j ∈ s, lengths k j := by
      simpa using prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.mpr hi)
        (fun j _ => le_trans zero_le_one (one j)) (fun j _ _ => one j)
    refine (t.trans r.prod).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right small (by linarith [a.scale])
  exact ⟨inputFactors q c a r.small r.kind size, by linarith [a.logs,log_pos a.scale],
    r.ne,r.j1,r.heights,r.vpos,r.large,r.prod,r.height,r.pos,r.bandLo,r.bandHi⟩

lemma PrimeLayer.input (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A) :
    LayerInput s v (lengths k) (packets c f k) W J (1+2*log X) X A h :=
  r.inputLogs a.logsOnly (by linarith [a.big,a.budget])

theorem PrimeLayer.long (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    (analytic : SmoothMoment s k f c W J X A) :
    LongBound s (lengths k) (packets c f k) W J X A := by
  intro i hi gt
  rcases r.kind i hi with mu|smooth
  · obtain ⟨z,hz⟩ := r.ne
    have nz : (packets c f k i).eval z ≠ 0 :=
      norm_pos_iff.mp ((r.vpos i hi).trans_le (r.large i hi z hz))
    unfold packets at nz
    rw [mu] at nz
    exact False.elim ((not_lt_of_ge (mu_is_short (J := J) a.logsOnly nz)) gt)
  · obtain ⟨P,keep,moment⟩ := analytic i hi smooth gt
    exact (removeZeroFrequency keep moment).trans_eq (by ring)

def primeLayers (ι : Type*) (X δ θ ν σ : ℝ) : Prop :=
  ∀ {q J : ℕ} [NeZero q] {s : Finset ι} {k : ι → ℕ} {v : ι → ℝ}
    {f : ι → ArithmeticFunction ℝ} {c : Cutoff} {h : ℝ} {W : Finset (Sample q)},
    PrimeLayer s v k f c W J X (X^δ) h →
    SmoothMoment s k f c W J X (X^δ) → layerSaving s v (lengths k) W X h θ ν σ

theorem primeLayerTransfer {δ θ ν σ : ℝ} (a : Allowance X (X^δ))
    (layers : allLayers ι X δ θ ν σ) : primeLayers ι X δ θ ν σ := by
  intro q J inst s k v f c h W r analytic
  exact layers (r.input a) (r.long a analytic)

end

end GoldbachReview
end
