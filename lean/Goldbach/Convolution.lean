import FromMoments


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

open LixiangAnalyticNumberTheory.SieveMethods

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
end GoldbachReview
