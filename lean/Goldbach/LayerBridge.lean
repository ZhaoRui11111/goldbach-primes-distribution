import Ordinary


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open scoped Classical
open Real
noncomputable section

variable {q : ℕ} [NeZero q] {W : Finset (Sample q)} {J : ℕ}

def radius (W : Finset (Sample q)) : ℝ := √((W.addEnergy W : ℝ)/W.card)

omit [NeZero q] in
theorem radiusFacts (hw : W.Nonempty) :
    1 ≤ radius W ∧ radius W ≤ W.card ∧
    (W.addEnergy W : ℝ) = (W.card : ℝ)*radius W^2 ∧
    √((W.card : ℝ)*W.addEnergy W) = (W.card : ℝ)*radius W := by
  have y1 : 1 ≤ (W.card : ℝ) := by exact_mod_cast hw.card_pos
  have y : 0 < (W.card : ℝ) := by linarith
  have hi : (W.addEnergy W : ℝ) ≤ (W.card : ℝ)^3 := by exact_mod_cast (energyRange W).2
  have lo : (W.card : ℝ)^2 ≤ (W.addEnergy W : ℝ) := by exact_mod_cast (energyRange W).1
  have en : (W.addEnergy W : ℝ) = (W.card : ℝ)*radius W^2 := by
    unfold radius
    rw [sq_sqrt (by positivity)]
    field_simp
  refine ⟨?_, ?_, en, ?_⟩
  · rw [radius, le_sqrt (by norm_num) (by positivity), le_div_iff₀ y]
    nlinarith
  · rw [radius, sqrt_le_iff, div_le_iff₀ y]
    exact ⟨y.le, by linarith⟩
  · rw [en, ← mul_assoc, ← sq, ← mul_pow, sqrt_sq (by unfold radius; positivity)]

lemma Heights.size (hj : 1 ≤ J) (hw : Heights W J) :
    (W.card : ℝ) ≤ 3 * ((q:ℝ)*J) := by
  let _ := Fintype.ofFinite (DirichletCharacter ℂ q)
  have sub : W ⊆ (univ : Finset (Additive (DirichletCharacter ℂ q))) ×ˢ
      Icc (-(J:ℤ)) (J:ℤ) := fun z hz => mem_product.mpr ⟨mem_univ _, mem_Icc.mpr (hw z hz)⟩
  have ct := card_le_card sub
  rw [card_product, card_univ, Fintype.card_additive, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Int.card_Icc] at ct
  have h₁ : ((J:ℤ)+1 - -(J:ℤ)).toNat ≤ 3*J := by omega
  have h := ct.trans (Nat.mul_le_mul (Nat.totient_le q) h₁)
  have d : W.card ≤ 3*(q*J) := h.trans_eq (by ring)
  exact_mod_cast d

/-- One subproduct with scale M and large value squared P*M. Its true
    support can extend up to A*M. K includes both losses explicitly. -/
structure Column (q : ℕ) (W : Finset (Sample q)) (M P K : ℝ) where
  I : Finset ℕ
  c : ℕ → ℂ
  C : ℝ
  A : ℝ
  dilation : 1 ≤ A
  supp : Support q I (A*M)
  coeff : ∀ n ∈ I, ‖c n‖ ≤ C
  large : ∀ z ∈ W, P*M ≤ ‖∑ n ∈ I, c n * phase q n z‖^2
  cost : (2*((Nat.log 2 ⌊A*M⌋₊:ℝ)+1)) * (2*32*(2*C^2)) * A^2 ≤ K

variable {M P K : ℝ}

omit [NeZero q] in
lemma Column.mass (B : Column q W M P K) :
    (∑ i ∈ B.I, ‖B.c i‖^2) ≤ B.A*M*B.C^2 := by
  have sub : B.I ⊆ Ioc 0 ⌊B.A*M⌋₊ := fun n hn => mem_Ioc.mpr
    ⟨(B.supp.bound n hn).1, Nat.le_floor (B.supp.bound n hn).2.1⟩
  have hc := card_le_card sub
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  calc
    _ ≤ ∑ _i ∈ B.I, B.C^2 := sum_le_sum fun i hi =>
      pow_le_pow_left₀ (norm_nonneg _) (B.coeff i hi) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc'.trans (Nat.floor_le B.supp.pos.le)) (sq_nonneg _)

theorem Column.ordinary (B : Column q W M P K) (hm : 0 < M)
    (hn : W.Nonempty) (hj : 1 ≤ J) (hw : Heights W J) :
    P ≤ K * max ((q:ℝ)*J/W.card) (M/W.card) := by
  have y : 0 < (W.card:ℝ) := by exact_mod_cast hn.card_pos
  have ap : 0 < B.A := by linarith [B.dilation]
  have cost : 64 * B.C^2 * B.A^2 ≤ K := by
    apply le_trans _ B.cost
    have nz : 0 ≤ (Nat.log 2 ⌊B.A*M⌋₊ : ℝ) := by positivity
    nlinarith [mul_nonneg nz (show 0 ≤ B.C^2 * B.A^2 by positivity)]
  let L := max ((q:ℝ)*J/W.card) (M/W.card)
  have l₁ := (div_le_iff₀ y).mp (show (q:ℝ)*J/W.card ≤ L from le_max_left ..)
  have l₂ := (div_le_iff₀ y).mp (show M/W.card ≤ L from le_max_right ..)
  have lp : 0 < L := by unfold L; positivity
  have bound : (q:ℝ)*J + B.A*M ≤ 2*B.A*(L*W.card) := by
    nlinarith [B.dilation, mul_le_mul_of_nonneg_left l₂ ap.le]
  apply (mul_le_mul_iff_left₀ (mul_pos hm y)).mp
  calc
    _ = ∑ _z ∈ W, P*M := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum B.large
    _ ≤ _ := ordinarySampling B.supp hj hw B.c
    _ ≤ 32*(2*B.A*(L*W.card))*(B.A*M*B.C^2) := by
      exact mul_le_mul (by gcongr) B.mass (by positivity) (by positivity)
    _ = 64*B.C^2*B.A^2*L*(M*W.card) := by ring
    _ ≤ _ := by change _ ≤ K*L*(M*W.card); gcongr

theorem Column.joint (B : Column q W M P K) (hm : 0 < M) (hp : 0 < P)
    (hn : W.Nonempty) (hj : 1 ≤ J) (hw : Heights W J) :
    P ≤ K * max (√(((q:ℝ)*J)*W.card)/radius W) (M/radius W) := by
  have ap : 0 < B.A := by linarith [B.dilation]
  obtain ⟨r,_,en,_⟩ := radiusFacts hn
  have rp : 0 < radius W := by linarith
  have pol := jointPolynomial B.supp.cover B.supp.pos B.coeff hn hj hw rp en
    (V := √(P*M)) (fun z hz => by rw [sq_sqrt (by positivity)]; exact B.large z hz)
  rw [sq_sqrt (by positivity), shells, card_product, card_range, card_univ, Fintype.card_bool] at pol
  push_cast at pol
  let L := max (√(((q:ℝ)*J)*W.card)/radius W) (M/radius W)
  have l₁ : √(((q:ℝ)*J)*W.card)/radius W ≤ L := le_max_left ..
  have l₂ : M/radius W ≤ L := le_max_right ..
  have lp : 0 < L := by unfold L; positivity
  have bound : max (√(((q:ℝ)*J)*W.card)/radius W) (B.A*M/radius W) ≤ B.A*L := by
    rw [mul_div_assoc]
    exact max_le (l₁.trans (le_mul_of_one_le_left lp.le B.dilation))
      (mul_le_mul_of_nonneg_left l₂ ap.le)
  calc
    P = P*M/(B.A*M)*B.A := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right pol ap.le
    _ ≤ (((Nat.log 2 ⌊B.A*M⌋₊:ℝ)+1)*2) * (2*32*(2*B.C^2)) * (B.A*L) * B.A := by gcongr
    _ = (2*((Nat.log 2 ⌊B.A*M⌋₊:ℝ)+1)) * (2*32*(2*B.C^2)) * B.A^2 * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right B.cost lp.le


section Family
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v m : ι → ℝ}

/-- Each subset, including the empty set, has a polynomial witness.
    No norm estimate or energy estimate for subproducts is an input. -/
structure Family (s : Finset ι) (v m : ι → ℝ) (W : Finset (Sample q)) (J : ℕ) (K : ℝ) where
  posV : ∀ i ∈ s, 0 < v i
  posM : ∀ i ∈ s, 0 < m i
  K3 : 3 ≤ K
  hn : W.Nonempty
  hj : 1 ≤ J
  hw : Heights W J
  column : ∀ a ⊆ s, Column q W (∏ i ∈ a, m i) (∏ i ∈ a, v i^2 / m i) K

omit [DecidableEq ι] in
theorem Family.layer (B : Family s v m W J K) :
    Layer s (fun i => v i^2/m i) m ((q:ℝ)*J) W.card (radius W) K := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have jp : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from B.hj)
  obtain ⟨r,ry,_⟩ := radiusFacts B.hn
  have hp : ∀ i ∈ s, 0 < v i^2 / m i := fun i h =>
    div_pos (pow_pos (B.posV i h) _) (B.posM i h)
  refine ⟨hp, B.posM, mul_pos qp jp, by exact_mod_cast B.hn.card_pos,
    B.K3, r, ry, B.hw.size B.hj, ?_, ?_⟩
  · exact fun a ha => (B.column a ha).ordinary (prod_pos fun i hi => B.posM i (ha hi))
      B.hn B.hj B.hw
  · exact fun a ha => (B.column a ha).joint (prod_pos fun i hi => B.posM i (ha hi))
      (prod_pos fun i hi => hp i (ha hi)) B.hn B.hj B.hw

/-- Formula (15) with finite losses and the original, unnormalised energy. -/
theorem Family.energyBound (B : Family s v m W J K) {H₁ : ℝ} (hh : (q:ℝ)*J ≤ H₁)
    (single : ∀ i ∈ s, v i^2/m i ≤ K * √(H₁/W.card)) :
    (∏ i ∈ s, v i)^2 * √((W.card:ℝ)*W.addEnergy W) ≤
      max (K^3 * √(((q:ℝ)*J)^3*H₁)) (K^2 * ∏ i ∈ s, m i) * ∏ i ∈ s, m i := by
  have h := jointBound B.layer hh single
  have mp := prod_pos B.posM
  rw [prod_div_distrib, prod_pow] at h
  rw [(radiusFacts B.hn).2.2.2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h mp.le)
  field_simp

/-- Formula (20) on the same sample set, retaining the individual-factor input. -/
theorem Family.productBound (B : Family s v m W J K)
    (single : ∀ i ∈ s, v i^2/m i ≤ K * √(((q:ℝ)*J)/W.card)) :
    let L := ∏ i ∈ s, m i
    let D := ((q:ℝ)*J)^2/L
    (∏ i ∈ s, v i)^2 * radius W^2 / L^2 ≤
      K^4 * max D (max (D ^ (2/3 : ℝ)) (radius W ^ (-1/2 : ℝ))) := by
  have h := finiteProduct B.layer single
  dsimp only at h ⊢
  rw [prod_div_distrib, prod_pow] at h
  refine le_trans (le_of_eq ?_) h
  ring

end Family
end
end GoldbachReview
