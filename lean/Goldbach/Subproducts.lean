import ShortFourth
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.ExponentialSums.LinearAndWeyl


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

variable {ι : Type*} {q J : ℕ} {s : Finset ι} {p : ι → Poly} {m v : ι → ℝ} {C : ℝ}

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
end GoldbachReview
