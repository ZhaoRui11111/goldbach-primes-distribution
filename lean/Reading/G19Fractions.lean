import G16Decomposition

/-! # 19　平移网格

控制既约分数的重数、间距、最近点与对数损失。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace GoldbachReview

open Finset
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
open MeasureTheory

section
variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

/-! ### GridShiftBasic -/

def gridCost (X T Q : ℝ) := 4/√T + 4*(1+log X)^2*Q^2/X

/-- One reduced shift after fixing the common divisor g. -/
structure GridLine (q g : ℕ) (Q : ℝ) (p : ℕ × ℕ) (v : ℝ) : Prop where
  dp : 0 < p.1
  bound : (p.1:ℝ) ≤ Q
  small : p.2 < p.1
  reduced : p.2.Coprime p.1
  gcd : q.gcd p.1 = g
  point : ∃ a : ℤ, v = (a:ℝ)/q - (p.2:ℝ)/p.1

lemma GridLine.gpos (h : GridLine q g Q p x) : 0 < g := by
  rw [← h.gcd]
  exact Nat.gcd_pos_of_pos_right _ h.dp

lemma GridLine.cancel (h : GridLine q g Q p x) : g * (p.1/g) = p.1 :=
  Nat.mul_div_cancel' (h.gcd ▸ Nat.gcd_dvd_right _ _)

lemma GridLine.recip (h : GridLine q g Q p x) : g * (q/g) = q :=
  Nat.mul_div_cancel' (h.gcd ▸ Nat.gcd_dvd_left _ _)

lemma GridLine.npos (h : GridLine q g Q p x) : 0 < p.1/g :=
  Nat.pos_of_mul_pos_left (h.cancel.symm ▸ h.dp : 0 < g * (p.1/g))

lemma GridLine.coprime (h : GridLine q g Q p x) :
    (p.1/g).Coprime ((q/g)*p.2) := by
  have a : (q/g).Coprime (p.1/g) := by
    rw [← h.gcd]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ h.dp)
  exact a.symm.mul_right (h.reduced.of_dvd_right ⟨g,by rw [mul_comm,h.cancel]⟩).symm

lemma GridLine.equation (qp : 0 < q) (h : GridLine q g Q p x) :
    ∃ a : ℤ, x * q * (↑(p.1/g):ℝ) = (a:ℝ) * ↑(p.1/g) - (↑(q/g):ℝ) * p.2 := by
  obtain ⟨a,ha⟩ := h.point
  refine ⟨a,?_⟩
  have e : (p.1:ℝ) * ↑(q/g) = (q:ℝ) * ↑(p.1/g) := by
    exact_mod_cast (show p.1 * (q/g) = q * (p.1/g) by
      calc
        _ = g * (p.1/g) * (q/g) := by rw [h.cancel]
        _ = _ := by rw [mul_right_comm,h.recip])
  have dp := h.dp
  rw [ha]
  field_simp
  linear_combination p.2 * e

/-! ### GridShiftFiber -/

lemma GridLine.denom_dvd (qp : 0 < q) (h : GridLine q g Q p x)
    (k : GridLine q g Q u x) : p.1/g ∣ u.1/g := by
  obtain ⟨a,ha⟩ := h.equation qp
  obtain ⟨b,hb⟩ := k.equation qp
  apply h.coprime.dvd_of_dvd_mul_left
  rw [← Int.natCast_dvd_natCast]
  refine ⟨(a-b)*(↑(u.1/g):ℤ) + ↑(q/g)*(u.2:ℤ),?_⟩
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_natCast,Nat.cast_mul]
  linear_combination (↑(u.1/g):ℝ) * ha - (↑(p.1/g):ℝ) * hb

lemma GridLine.eq_pair (qp : 0 < q) (h : GridLine q g Q p x)
    (k : GridLine q g Q u x) (e : p.2/(p.1/g) = u.2/(u.1/g)) : p = u := by
  have d := Nat.dvd_antisymm (h.denom_dvd qp k) (k.denom_dvd qp h)
  have hd : p.1 = u.1 := by rw [← h.cancel,d,k.cancel]
  obtain ⟨a,ha⟩ := h.equation qp
  obtain ⟨b,hb⟩ := k.equation qp
  rw [← d] at hb e
  have m : p.2 ≡ u.2 [MOD (p.1/g)] := by
    have c : (p.1/g).Coprime (q/g) :=
      (Nat.coprime_mul_iff_right.mp h.coprime).1
    apply Nat.ModEq.cancel_left_of_coprime c
    rw [Nat.modEq_iff_dvd]
    refine ⟨b-a,?_⟩
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Nat.cast_mul]
    linear_combination hb - ha
  refine Prod.ext hd ?_
  have z := Nat.mod_add_div p.2 (p.1/g)
  rw [show p.2 % (p.1/g) = u.2 % (p.1/g) from m,e,Nat.mod_add_div] at z
  exact z.symm

theorem grid_multiplicity (qp : 0 < q) (S : Finset (ℕ × ℕ))
    (h : ∀ p ∈ S, GridLine q g Q p x) : S.card ≤ g := by
  let f := fun p : ℕ × ℕ => p.2/(p.1/g)
  have e : Set.InjOn f S := fun _ ha _ hb he => (h _ ha).eq_pair qp (h _ hb) he
  rw [← card_image_of_injOn e]
  refine (card_le_card (show S.image f ⊆ range g from ?_)).trans_eq (card_range _)
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  have t := h p hp
  exact mem_range.mpr ((Nat.div_lt_iff_lt_mul t.npos).mpr (t.small.trans_eq t.cancel.symm))

lemma GridLine.sep (qp : 0 < q) (Qp : 0 < Q) (h : GridLine q g Q p x)
    (k : GridLine q g Q u y) (ne : x ≠ y) :
    (g:ℝ)^2/(q*Q^2) ≤ |x-y| := by
  obtain ⟨a,ha⟩ := h.equation qp
  obtain ⟨b,hb⟩ := k.equation qp
  let z : ℤ := (a*↑(p.1/g) - ↑(q/g)*↑p.2)*↑(u.1/g) -
    (b*↑(u.1/g) - ↑(q/g)*↑u.2)*↑(p.1/g)
  have e : (z:ℝ) = (x-y) * q * ↑(p.1/g) * ↑(u.1/g) := by
    unfold z
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    rw [← ha,← hb]
    ring
  have zp : z ≠ 0 := by
    have p1 := h.npos
    have p2 := k.npos
    have t : (z:ℝ) ≠ 0 := by
      rw [e]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ne)
        (by positivity)) (by positivity)) (by positivity)
    exact fun he => t (by simp [he])
  have w : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs zp
  simp only [e,abs_mul,Nat.abs_cast] at w
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ |x-y| * q * ↑(p.1/g) * ↑(u.1/g) * (g:ℝ)^2 := le_mul_of_one_le_left (by positivity) w
    _ = |x-y| * (q * ((p.1:ℝ) * (u.1:ℝ))) := by
      rw [← show (g:ℝ) * ↑(p.1/g) = p.1 by exact_mod_cast h.cancel,
        ← show (g:ℝ) * ↑(u.1/g) = u.1 by exact_mod_cast k.cancel]
      ring
    _ ≤ _ := by rw [sq]; gcongr <;> first | exact h.bound | exact k.bound

end

section
variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

variable {δ a b z : ℝ}

/-! ### GridShiftHarmonic -/

lemma grid_diameter (S : Finset ℝ) (dp : 0 < δ)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |i-j|)
    (ab : a ≤ b) (m : ∀ i ∈ S, a ≤ i ∧ i ≤ b) :
    (S.card:ℝ)*δ ≤ b-a+δ := by
  induction S using Finset.induction_on_max generalizing b with
  | empty => simp; linarith
  | insert i S hi ih =>
    have e : i ∉ S := fun h => (hi i h).false
    obtain ⟨l,r⟩ := m i (mem_insert_self ..)
    rw [card_insert_of_notMem e,Nat.cast_add,Nat.cast_one]
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.cast_zero]
      linarith
    have h' : ∀ j ∈ S, a ≤ j ∧ j ≤ i-δ := by
      intro j hj
      have k := hi j hj
      have w := sep i (mem_insert_self ..) j (mem_insert_of_mem hj) k.ne'
      rw [abs_of_nonneg (sub_nonneg.mpr k.le)] at w
      exact ⟨(m j (mem_insert_of_mem hj)).1,by linarith⟩
    obtain ⟨j,hj⟩ := h
    have t := ih (fun v hv u hu => sep v (mem_insert_of_mem hv) u (mem_insert_of_mem hu))
      ((h' j hj).1.trans (h' j hj).2) h'
    linarith

lemma grid_harmonic (S : Finset ℝ) (dp : 0 < δ) (xp : 0 < X)
    (sep : ∀ i ∈ insert z S, ∀ j ∈ insert z S, i ≠ j → δ ≤ |i-j|)
    (nz : z ∉ S) (close : ∀ i ∈ S, |x-z| ≤ |x-i|) :
    ∑ i ∈ S, (1+X*|x-i|)⁻¹ ≤ (2/(X*δ)) * ∑ n ∈ Icc 1 S.card, (1:ℝ)/n := by
  induction S using Finset.induction_on_max_value (fun i => |x-i|) with
  | empty => simp
  | insert i S e hi ih =>
    have d : ((S.card:ℝ)+1)*δ ≤ 2*|x-i| := by
      have b := grid_diameter (insert z (insert i S)) dp sep
        (show x-|x-i| ≤ x+|x-i| by linarith [abs_nonneg (x-i)]) (by
          intro y hy
          have t : |x-y| ≤ |x-i| := by
            rcases mem_insert.mp hy with rfl|h
            · exact close i (mem_insert_self ..)
            rcases mem_insert.mp h with rfl|h
            · exact le_rfl
            exact hi y h
          constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)])
      rw [card_insert_of_notMem nz,card_insert_of_notMem e] at b
      push_cast at b
      linarith
    have sub : insert z S ⊆ insert z (insert i S) := insert_subset_insert z (subset_insert _ _)
    have t := ih (fun v hv u hu => sep v (sub hv) u (sub hu))
      (fun m => nz (mem_insert_of_mem m)) (fun j hj => close j (mem_insert_of_mem hj))
    rw [sum_insert e,card_insert_of_notMem e,sum_Icc_succ_top (by omega),mul_add,add_comm]
    apply add_le_add t
    rw [Nat.cast_add,Nat.cast_one,← one_div,div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left d xp.le]

end

section
variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

/-! ### GridShiftNear -/

lemma grid_tau_sqrt {d : ℕ} (dp : 0 < d) : tau d ≤ 2*√d := by
  let S := Icc 1 ⌊√(d:ℝ)⌋₊
  have h : d.divisors ⊆ S ∪ S.image (fun i => d/i) := by
    intro i hi
    have e := (Nat.mem_divisors.mp hi).1
    have ip := Nat.pos_of_dvd_of_pos e dp
    by_cases l : (i:ℝ) ≤ √d
    · exact mem_union_left _ (mem_Icc.mpr ⟨ip,(Nat.le_floor_iff (sqrt_nonneg _)).mpr l⟩)
    have b : ((d/i:ℕ):ℝ) ≤ √d := by
      by_contra! z
      have m := (mul_lt_mul_of_pos_left z (by positivity : 0 < √(d:ℝ))).trans
        (mul_lt_mul_of_pos_right (not_le.mp l) ((sqrt_nonneg _).trans_lt z))
      rw [mul_self_sqrt (Nat.cast_nonneg _),← Nat.cast_mul,Nat.mul_div_cancel' e] at m
      exact (lt_irrefl _ m)
    exact mem_union_right _ (mem_image.mpr ⟨d/i,mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd dp e) ip,(Nat.le_floor_iff (sqrt_nonneg _)).mpr b⟩,
      Nat.div_div_self e dp.ne'⟩)
  have t := (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  unfold tau
  refine (Nat.cast_le.mpr t).trans ?_
  simp only [S,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_add]
  linarith [Nat.floor_le (sqrt_nonneg (d:ℝ))]

lemma GridLine.exclude (qp : 0 < q) (xp : 0 < X)
    (h : GridLine q g Q p y) (m : x ∈ minorAway p.1 T (T/(2*X))) :
    √T ≤ 2 * √(↑(q/g):ℝ) * (1+X*|x-y|) := by
  have gp := h.gpos
  have rp : 0 < q/g := Nat.pos_of_mul_pos_left (show 0 < g*(q/g) by rw [h.recip]; exact qp)
  have l : 1 ≤ (↑(q/g):ℝ) := by exact_mod_cast rp
  have big := one_le_sqrt.mpr l
  have w : 0 ≤ X*|x-y| := by positivity
  rcases le_total (↑(q/g):ℝ) T with a|b
  · have e : ∃ n : ℤ, y = (n:ℝ)/(p.1 * ↑(q/g)) := by
      obtain ⟨c,hc⟩ := h.equation qp
      have t : (p.1:ℝ) * ↑(q/g) = (q:ℝ) * ↑(p.1/g) := by
        exact_mod_cast (show p.1 * (q/g) = q * (p.1/g) by
          calc
            _ = g * (p.1/g) * (q/g) := by rw [h.cancel]
            _ = _ := by rw [mul_right_comm,h.recip])
      refine ⟨c*↑(p.1/g) - ↑(q/g)*↑p.2,?_⟩
      have dp := h.dp
      rw [eq_div_iff (by positivity),t,← mul_assoc,hc]
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    obtain ⟨n,hn⟩ := e
    have j := m _ rp a n
    rw [← hn,div_lt_iff₀ (by positivity)] at j
    have sl : √T ≤ T := by nlinarith [sq_sqrt (zero_le_one.trans (l.trans a)),l.trans a]
    refine sl.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right big w]
  · nlinarith [sqrt_le_sqrt b,mul_nonneg (sqrt_nonneg (↑(q/g):ℝ)) w]

lemma grid_tau_pos {d : ℕ} (dp : 0 < d) : 0 < tau d := zero_lt_one.trans_le (tau_ge_one_major dp)

lemma GridLine.near_weight (qp : 0 < q) (xp : 0 < X) (tp : 0 < T)
    (h : GridLine q g Q p y) (m : x ∈ minorAway p.1 T (T/(2*X))) :
    (tau p.1)⁻¹ * ((q:ℝ)*(1+X*|x-y|))⁻¹ ≤ 4/(g*tau q*√T) := by
  have gp := h.gpos
  have a := grid_tau_pos h.dp
  have b := grid_tau_pos qp
  have rp : 0 < q/g := Nat.pos_of_mul_pos_left (show 0 < g*(q/g) by rw [h.recip]; exact qp)
  have t : tau q ≤ tau p.1 * (2*√(↑(q/g):ℝ)) := by
    have z : tau q ≤ tau g * tau (q/g) := by
      have l := LixiangAnalyticNumberTheory.DivisorProblems.card_divisors_mul_le g (q/g)
      rw [h.recip] at l
      unfold tau
      exact_mod_cast l
    exact z.trans (mul_le_mul (tau_mono ⟨p.1/g,h.cancel.symm⟩ h.dp) (grid_tau_sqrt rp)
      (grid_tau_pos rp).le a.le)
  rw [← mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_assoc]
  calc
    _ ≤ (g:ℝ) * ((tau p.1 * (2*√(↑(q/g):ℝ))) *
        (2*√(↑(q/g):ℝ)*(1+X*|x-y|))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul t (h.exclude qp xp m) (sqrt_nonneg _) (by positivity)) (by positivity)
    _ = 4 * (tau p.1 * ((g:ℝ)*↑(q/g)*(1+X*|x-y|))) := by
      ring_nf
      rw [sq_sqrt (by positivity)]
      ring
    _ = _ := by rw [← Nat.cast_mul,h.recip]

/-! ### GridShiftMass -/

def gridMass (q : ℕ) (X x : ℝ) (p : ℕ × ℕ) (y : ℝ) :=
  (tau p.1)⁻¹ * ((q:ℝ)*(1+X*|x-y|))⁻¹

lemma grid_card (S : Finset (ℕ × ℕ)) (h : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1)
    (Qp : 0 < Q) : (S.card:ℝ) ≤ Q^2 := by
  have e : S ⊆ Icc 1 ⌊Q⌋₊ ×ˢ range ⌊Q⌋₊ := by
    intro p hp
    obtain ⟨l,r,b⟩ := h p hp
    have t := (Nat.le_floor_iff Qp.le).mpr r
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨l,t⟩,mem_range.mpr (b.trans_le t)⟩
  refine (Nat.cast_le.mpr (card_le_card e)).trans ?_
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range,Nat.cast_mul,sq]
  exact mul_self_le_mul_self (by positivity) (Nat.floor_le Qp.le)

lemma grid_fiber_weight (qp : 0 < q) (xp : 0 < X) (tp : 0 < T)
    (gp : 0 < g) (S : Finset (ℕ × ℕ)) (h : ∀ p ∈ S,
      GridLine q g Q p y ∧ x ∈ minorAway p.1 T (T/(2*X))) :
    (∑ p ∈ S, gridMass q X x p y) ≤ 4/(tau q*√T) ∧
      (∑ p ∈ S, gridMass q X x p y) ≤ (g:ℝ)/q * (1+X*|x-y|)⁻¹ := by
  have c : (S.card:ℝ) ≤ g := Nat.cast_le.mpr (grid_multiplicity qp S (fun p hp => (h p hp).1))
  have tq := grid_tau_pos qp
  constructor
  · refine (sum_le_sum (s:=S) (fun p hp => (h p hp).1.near_weight qp xp tp
      (h p hp).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    field_simp
  · have w (p : ℕ × ℕ) (hp : p ∈ S) :
        gridMass q X x p y ≤ ((q:ℝ)*(1+X*|x-y|))⁻¹ :=
      mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
        (tau_ge_one_major (h _ hp).1.dp))
    refine (sum_le_sum w).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    rw [mul_inv,div_eq_mul_inv,mul_assoc]

/-! ### GridShiftGroup -/

lemma grid_distant (xp : 1 ≤ X) (gp : 0 < g) (qp : 0 < q) (Qp : 0 < Q)
    {z : ℝ} (S : Finset ℝ) (small : (S.card:ℝ) ≤ X)
    (sep : ∀ i ∈ insert z S, ∀ j ∈ insert z S, i ≠ j → (g:ℝ)^2/(q*Q^2) ≤ |i-j|)
    (nz : z ∉ S) (close : ∀ i ∈ S, |x-z| ≤ |x-i|) :
    ∑ i ∈ S, ((g:ℝ)/q) * (1+X*|x-i|)⁻¹ ≤
      4*(1+log X)*Q^2/X * (1/g) := by
  have l := log_nonneg xp
  have x0 : 0 < X := zero_lt_one.trans_le xp
  have h : (∑ i ∈ Icc 1 S.card, (1:ℝ)/i) ≤ 1+log X := by
    simpa using major_harmonic xp S.card small 0
  have t := grid_harmonic S (by positivity) x0 sep nz close
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_left h (by positivity)))
    (show 0 ≤ (g:ℝ)/q by positivity)).trans ?_
  calc
    _ = 2*(1+log X)*Q^2/X * (1/g) := by field_simp
    _ ≤ _ := by gcongr; norm_num

theorem grid_group (xp : 1 ≤ X) (tp : 0 < T) (Qp : 0 < Q) (Qb : Q^2 ≤ X)
    (qp : 0 < q) (gp : 0 < g) (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℝ)
    (h : ∀ p ∈ S, GridLine q g Q p (v p) ∧ x ∈ minorAway p.1 T (T/(2*X))) :
    ∑ p ∈ S, gridMass q X x p (v p) ≤
      4/(tau q*√T) + 4*(1+log X)*Q^2/X * (1/g) := by
  have x0 := zero_lt_one.trans_le xp
  have l := log_nonneg xp
  have tq := grid_tau_pos qp
  rcases S.eq_empty_or_nonempty with rfl|hne
  · rw [sum_empty]
    positivity
  let U := S.image v
  obtain ⟨z,hz,k⟩ := exists_min_image U (fun i => |x-i|) (hne.image v)
  have sep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → (g:ℝ)^2/(q*Q^2) ≤ |i-j| := by
    intro i hi j hj ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    exact (h p hp).1.sep qp Qp (h u hu).1 ne
  have small : ((U.erase z).card:ℝ) ≤ X := by
    refine (Nat.cast_le.mpr ((card_le_card (erase_subset ..)).trans card_image_le)).trans ?_
    exact (grid_card S (fun p hp =>
      ⟨(h p hp).1.dp,(h p hp).1.bound,(h p hp).1.small⟩) Qp).trans Qb
  have tail := grid_distant xp gp qp Qp (U.erase z) small
    (by rw [insert_erase hz]; exact sep) (notMem_erase _ _)
    (fun i hi => k i (mem_of_mem_erase hi))
  have fiber (y : ℝ) :
      (∑ p ∈ S with v p = y, gridMass q X x p (v p)) ≤ 4/(tau q*√T) ∧
      (∑ p ∈ S with v p = y, gridMass q X x p (v p)) ≤ (g:ℝ)/q * (1+X*|x-y|)⁻¹ := by
    rw [sum_congr (s₁:=S.filter (fun p => v p = y)) rfl
      (g:=fun p => gridMass q X x p y) (fun p hp => by rw [(mem_filter.mp hp).2])]
    apply grid_fiber_weight qp x0 tp gp
    intro p hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    exact ⟨e ▸ (h p m).1,(h p m).2⟩
  have u : ∀ i ∈ S, v i ∈ U := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to u,← add_sum_erase U _ hz]
  exact add_le_add (fiber z).1 ((sum_le_sum (fun i _ => (fiber i).2)).trans tail)

/-! ### GridShiftPoint -/

lemma grid_positive (xp : 1 ≤ X) (tp : 0 < T) (Qp : 0 < Q) (Qb : Q^2 ≤ X)
    (qp : 0 < q) (qb : (q:ℝ) ≤ X)
    (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℝ)
    (h : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      x ∈ minorAway p.1 T (T/(2*X)) ∧ ∃ a : ℤ, v p = (a:ℝ)/q - (p.2:ℝ)/p.1) :
    (∑ p ∈ S, gridMass q X x p (v p)) ≤ gridCost X T Q := by
  let d := fun p : ℕ × ℕ => q.gcd p.1
  have hd : ∀ p ∈ S, d p ∈ q.divisors :=
    fun p _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,qp.ne'⟩
  have group (g : ℕ) (hg : g ∈ q.divisors) :
      ∑ p ∈ S with d p = g, gridMass q X x p (v p) ≤
        4/(tau q*√T) + 4*(1+log X)*Q^2/X * (1/g) := by
    apply grid_group xp tp Qp Qb qp (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 qp)
    intro p hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    obtain ⟨l,r,b,c,f,t⟩ := h _ m
    exact ⟨⟨l,r,b,c,e,t⟩,f⟩
  have H : ∑ g ∈ q.divisors, (1:ℝ)/g ≤ 1+log X := by
    have sub : q.divisors ⊆ Icc 1 q := by
      intro g hg
      have dv := (Nat.mem_divisors.mp hg).1
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv qp,Nat.le_of_dvd qp dv⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
    simpa using major_harmonic xp q qb 0
  have l := log_nonneg xp
  have b := grid_tau_pos qp
  rw [← sum_fiberwise_of_maps_to hd]
  refine (sum_le_sum group).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,gridCost]
  apply add_le_add
  · change tau q * _ ≤ _
    exact le_of_eq (by field_simp)
  · refine (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq ?_
    ring

variable {σ : ℝ}

theorem grid_shift_point (xp : 1 ≤ X) (tp : 0 < T) (Qp : 0 < Q) (Qb : Q^2 ≤ X)
    (qp : 0 < q) (qb : (q:ℝ) ≤ X) (sg : σ = 1 ∨ σ = -1)
    (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℝ)
    (h : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      x ∈ minorAway p.1 T (T/(2*X)) ∧ ∃ a : ℤ, v p = (a:ℝ)/q - σ*((p.2:ℝ)/p.1)) :
    (∑ p ∈ S, (tau p.1)⁻¹ * ((q:ℝ)*(1+X*|x-v p|))⁻¹) ≤ gridCost X T Q := by
  rcases sg with rfl|rfl
  · simp only [one_mul] at h
    exact grid_positive xp tp Qp Qb qp qb S v h
  have w : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      -x ∈ minorAway p.1 T (T/(2*X)) ∧ ∃ a : ℤ, -v p = (a:ℝ)/q - (p.2:ℝ)/p.1 := by
    intro p hp
    obtain ⟨l,r,b,c,m,a,e⟩ := h p hp
    refine ⟨l,r,b,c,?_, -a,by rw [e,Int.cast_neg]; ring⟩
    intro d dp dt n
    have t := m d dp dt (-n)
    rw [Int.cast_neg,neg_div,← abs_neg,neg_sub] at t
    rw [sub_eq_add_neg,add_comm]
    rwa [sub_eq_add_neg] at t
  have z := grid_positive xp tp Qp Qb qp qb S (fun p => -v p) w
  simpa only [gridMass,neg_sub_neg,abs_sub_comm x] using z

end

section
variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

variable {σ : ℝ} {M f : ℕ}

/-! ### GridShiftTotal -/

theorem grid_shift_total (xp : 1 ≤ X) (tp : 0 < T) (Qp : 0 < Q) (Qb : Q^2 ≤ X)
    (mb : (M:ℝ) ≤ X) (fp : 0 < f) (sg : σ = 1 ∨ σ = -1)
    (S : ℕ → Finset (ℕ × ℕ)) (v : ℕ → ℕ × ℕ → ℝ)
    (h : ∀ q ∈ Icc 1 M, f ∣ q → ∀ p ∈ S q,
      0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      x ∈ minorAway p.1 T (T/(2*X)) ∧ ∃ a : ℤ, v q p = (a:ℝ)/q - σ*((p.2:ℝ)/p.1)) :
    (∑ q ∈ Icc 1 M with f ∣ q, (f:ℝ)/q *
      ∑ p ∈ S q, (tau p.1)⁻¹ * ((q:ℝ)*(1+X*|x-v q p|))⁻¹) ≤
        (1+log X)*gridCost X T Q := by
  have cp : 0 ≤ gridCost X T Q := by
    have z := zero_lt_one.trans_le xp
    unfold gridCost
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (reciprocal_multiples xp mb fp) cp)
  rw [sum_mul]
  refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨t,b⟩ := mem_filter.mp hq
  obtain ⟨l,r⟩ := mem_Icc.mp t
  exact grid_shift_point xp tp Qp Qb l ((Nat.cast_le.mpr r).trans mb) sg (S q) (v q) (h q t b)

end

section
variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

variable {σ : ℝ} {f : ℕ}

/-! ### GridShiftImage -/

/-- Uniform bound for one assigned coordinate per reduced fraction.
    The assignment, integer lift and conductor multiple can vary independently. -/
theorem grid_shift_image (xp : 1 ≤ X) (tp : 0 < T) (Qp : 0 < Q) (Qb : Q^2 ≤ X)
    (fp : 0 < f) (sg : σ = 1 ∨ σ = -1)
    (S : Finset (ℕ × ℕ)) (H : ℕ × ℕ → ℝ) {D : ℝ} (dp : 0 ≤ D)
    (h : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      x ∈ minorAway p.1 T (T/(2*X)) ∧
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ X ∧ f ∣ q ∧ ∃ a : ℤ,
        H p ≤ D*((f:ℝ)/q)*((q:ℝ)*(1+X*|x-((a:ℝ)/q-σ*((p.2:ℝ)/p.1))|))⁻¹) :
    (∑ p ∈ S, (tau p.1)⁻¹ * H p) ≤ D*((1+log X)*gridCost X T Q) := by
  have x0 := zero_lt_one.trans_le xp
  have e : ∀ p ∈ S, ∃ (q : ℕ) (a : ℤ), q ∈ (Icc 1 ⌊X⌋₊).filter (fun u => f ∣ u) ∧
      H p ≤ D*((f:ℝ)/q)*((q:ℝ)*(1+X*|x-((a:ℝ)/q-σ*((p.2:ℝ)/p.1))|))⁻¹ := by
    intro p hp
    obtain ⟨_,_,_,_,_,q,l,r,u,a,b⟩ := h p hp
    exact ⟨q,a,mem_filter.mpr ⟨mem_Icc.mpr ⟨l,(Nat.le_floor_iff x0.le).mpr r⟩,u⟩,b⟩
  choose! k a m t using e
  let U := fun q => S.filter (fun p => k p = q)
  let v := fun (q : ℕ) (p : ℕ × ℕ) => (a p:ℝ)/q-σ*((p.2:ℝ)/p.1)
  have b := grid_shift_total (x:=x) xp tp Qp Qb (Nat.floor_le x0.le) fp sg U v (by
    intro q _ _ p hp
    obtain ⟨l,r,w,c,d,_⟩ := h p (mem_filter.mp hp).1
    exact ⟨l,r,w,c,d,a p,rfl⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b dp)
  rw [← sum_fiberwise_of_maps_to m, mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨i,j⟩ := mem_filter.mp hp
  have p0 := grid_tau_pos (h p i).1
  have y := t p i
  rw [j] at y
  refine (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (tau p.1)⁻¹)).trans_eq ?_
  unfold v
  ring

end

section
variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

variable {θ : ℝ}

/-! ### GridShiftLog -/

lemma gridCost_nonnegative (xp : 0 < X) (T Q : ℝ) : 0 ≤ gridCost X T Q := by
  unfold gridCost
  positivity

lemma grid_scale (xp : 1 ≤ X) (th : θ ≤ 1/2) : (X^θ)^2 ≤ X := by
  rw [← rpow_mul_natCast (zero_le_one.trans xp)]
  exact rpow_le_self_of_one_le xp (by push_cast; linarith)

theorem gridCost_asymptotic (th : θ < 1/2) (P : ℝ) :
    ∀ᶠ X : ℝ in atTop, gridCost X (log X^P) (X^θ) ≤ 5*log X^(-P/2) := by
  have e : 0 < 1-2*θ := by linarith
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop (2+P/2) e).bound (by norm_num : (0:ℝ)<1/16)]
      with X xp l h
  have p := log_pos xp
  have t := zero_lt_one.trans xp
  simp only [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos p _),
    abs_of_pos (rpow_pos_of_pos t _)] at h
  rw [rpow_add p, rpow_two] at h
  have a : 4/√(log X^P) = 4*log X^(-P/2) := by
    rw [sqrt_eq_rpow,← rpow_mul p.le,show P * (1/2:ℝ) = P/2 by ring,
      neg_div,rpow_neg p.le,div_eq_mul_inv]
  have b : 4*(1+log X)^2*(X^θ)^2/X ≤ log X^(-P/2) := by
    rw [neg_div,rpow_neg p.le,← one_div,div_le_div_iff₀ t (by positivity),one_mul]
    calc
      _ ≤ 4*(2*log X)^2*(X^θ)^2*log X^(P/2) := by gcongr; linarith
      _ = 16*(log X^2*log X^(P/2))*(X^θ)^2 := by ring
      _ ≤ 16*(1/16*X^(1-2*θ))*(X^θ)^2 := by gcongr
      _ = X := by
        rw [← rpow_mul_natCast t.le,show 16*(1/16*X^(1-2*θ)) = X^(1-2*θ) by ring,
          ← rpow_add t,show 1-2*θ+θ*(↑(2:ℕ):ℝ) = 1 by push_cast; ring,rpow_one]
  rw [gridCost,a]
  linarith

end

section
variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

variable {θ G C P : ℝ}

/-! ### GridShiftChoice -/

theorem gridCost_power (th : θ < 1/2) (h : 62*(C+G+11) ≤ P) :
    ∀ᶠ X : ℝ in atTop, log X^C * gridCost X (log X^P) (X^θ)^(1/31:ℝ)
      ≤ log X^(-G-10) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 5),
    gridCost_asymptotic th P] with X xp l m
  have lg := log_pos xp
  have p := zero_lt_one.trans xp
  have b : gridCost X (log X^P) (X^θ) ≤ log X^(1 + -P/2) := by
    rw [rpow_add lg,rpow_one]
    exact m.trans (mul_le_mul_of_nonneg_right l (by positivity))
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (gridCost_nonnegative p _ _) b
    (by norm_num : (0:ℝ) ≤ 1/31)) (by positivity : 0 ≤ log X^C)).trans ?_
  rw [← rpow_mul lg.le,← rpow_add lg]
  exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

end

end GoldbachReview
end
