import Energy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview

open scoped Pointwise
open Real
variable {G α : Type*} [AddCommGroup G] [DecidableEq G]

/-- Bessel bound for arbitrary coefficient vectors, only on a specified support.
    In (14) the two supports have heights at most J and 2J respectively. -/
def Sampling (I : Finset α) (t : α → G → ℂ) (W : Finset G) (B : ℝ) : Prop :=
  ∀ c : G → ℂ, (∑ i ∈ I, ‖∑ a ∈ W, c a * t i a‖^2) ≤ B * ∑ a ∈ W, ‖c a‖^2

omit [AddCommGroup G] [DecidableEq G] in
theorem secondMoment {I : Finset α} {t : α → G → ℂ} {W : Finset G} {B : ℝ}
    (hs : Sampling I t W B) :
    (∑ i ∈ I, ‖∑ a ∈ W, t i a‖^2) ≤ B * (W.card : ℝ) := by
  simpa using hs (fun _ => 1)

theorem fourthMoment {I : Finset α} {t : α → G → ℂ} {W : Finset G} {B : ℝ}
    (hs : Sampling I t (W + W) B)
    (mul : ∀ i ∈ I, ∀ a b, t i (a+b) = t i a * t i b) :
    (∑ i ∈ I, ‖∑ a ∈ W, t i a‖^4) ≤ B * (W.addEnergy W : ℝ) := by
  let count (z : G) := ((W ×ˢ W).filter fun ab => ab.1+ab.2=z).card
  have hf : ∀ ab ∈ W ×ˢ W, (fun ab : G × G => ab.1 + ab.2) ab ∈ W + W := by
    intro ab hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact mem_add.mpr ⟨_,ha,_,hb,rfl⟩
  have eq (i : α) (hi : i ∈ I) :
      (∑ a ∈ W, t i a)^2 = ∑ z ∈ W + W, (count z : ℂ) * t i z := by
    have h := sum_fiberwise_of_maps_to hf (fun ab => t i (ab.1+ab.2))
    rw [sq, sum_mul_sum, ← sum_product' W W (fun a b => t i a * t i b)]
    simp_rw [← mul i hi]
    rw [← h]
    apply sum_congr rfl
    intro z _
    calc
      _ = ∑ _ab ∈ (W ×ˢ W).filter (fun ab => ab.1 + ab.2 = z), t i z := by
        refine sum_congr rfl fun ab hab => ?_
        rw [(mem_filter.mp hab).2]
      _ = _ := by simp [count]
  have hE : (W.addEnergy W : ℝ) = ∑ z ∈ W + W, ‖(count z : ℂ)‖^2 := by
    rw [pairEnergy]
    simp [count]
  rw [hE]
  refine le_trans (le_of_eq ?_) (hs (fun z => (count z : ℂ)))
  refine sum_congr rfl fun i hi => ?_
  rw [← eq i hi, norm_pow]
  ring

/-- Cubic estimate in one ratio shell. E = Y R² is exact. -/
theorem shellCubic (I : Finset α) (t : α → ℝ) {D H L Y R : ℝ}
    (hd : 0 < D) (hh : 0 < H) (hl : 1 ≤ L) (hy : 0 < Y) (hr : 0 < R)
    (ht : ∀ a ∈ I, 0 ≤ t a)
    (triv : (∑ a ∈ I, (t a)^2) ≤ D^2*Y^2)
    (second : (∑ a ∈ I, (t a)^2) ≤ L*(H+D^2)*Y)
    (fourth : (∑ a ∈ I, (t a)^4) ≤ L*(H+D^2)*(Y*R^2)) :
    (∑ a ∈ I, (t a)^3) ≤ 2*L*D*Y*R*max (√(H*Y)) D := by
  have hL : 0 < L := by linarith
  have cs := sum_mul_sq_le_sq_mul_sq I t (fun a => (t a)^2)
  simp_rw [show ∀ z : ℝ, z * z^2 = z^3 from fun z => by ring,
    show ∀ z : ℝ, (z^2)^2 = z^4 from fun z => by ring] at cs
  have nonneg : 0 ≤ ∑ a ∈ I, (t a)^3 := sum_nonneg fun i hi => pow_nonneg (ht i hi) _
  rcases le_total (D^2) H with small | big
  · refine le_trans (b := 2*L*D*Y*R*√(H*Y)) ?_ (by gcongr; exact le_max_left _ _)
    apply (sq_le_sq₀ nonneg (by positivity)).mp
    have est : L*(H+D^2) ≤ (2*L)^2*H := by
      calc
        _ ≤ L*(H+H) := by gcongr
        _ = (2*L)*H := by ring
        _ ≤ _ := by gcongr; nlinarith
    refine cs.trans ?_
    calc
      _ ≤ (D^2*Y^2)*((2*L)^2*H*(Y*R^2)) := by
        exact mul_le_mul triv (fourth.trans (mul_le_mul_of_nonneg_right est (by positivity)))
          (by positivity) (by positivity)
      _ = _ := by rw [mul_pow _ (√(H*Y)), sq_sqrt (by positivity)]; ring
  · refine le_trans (b := 2*L*D*Y*R*D) ?_ (by gcongr; exact le_max_right _ _)
    apply (sq_le_sq₀ nonneg (by positivity)).mp
    refine cs.trans ?_
    calc
      _ ≤ (L*(D^2+D^2)*Y)*(L*(D^2+D^2)*(Y*R^2)) := by
        apply mul_le_mul (second.trans (by gcongr)) (fourth.trans (by gcongr)) <;> positivity
      _ = _ := by ring

variable {β : Type*} [DecidableEq α]

/-- Parameters for a single block of *distinct* ratios. -/
structure Block (W : Finset G) (I : Finset α) (t : α → G → ℂ)
    (D H L : ℝ) : Prop where
  scale : 0 < D
  count : (I.card : ℝ) ≤ D^2
  unit : ∀ i ∈ I, ∀ a ∈ W, ‖t i a‖ ≤ 1
  mul : ∀ i ∈ I, ∀ a b, t i (a+b) = t i a * t i b
  one : Sampling I t W (L*(H+D^2))
  two : Sampling I t (W+W) (L*(H+D^2))

omit [DecidableEq α] in
theorem Block.estimate {W : Finset G} {I : Finset α} {t : α → G → ℂ}
    {D H L R : ℝ} (b : Block W I t D H L)
    (hn : W.Nonempty) (hh : 0 < H) (hl : 1 ≤ L) (hr : 0 < R)
    (e : (W.addEnergy W : ℝ) = (W.card : ℝ)*R^2) :
    (∑ i ∈ I, ‖∑ a ∈ W, t i a‖^3) ≤
      2*L*D*(W.card : ℝ)*R*max (√(H*W.card)) D := by
  have h4 := fourthMoment b.two b.mul
  rw [e] at h4
  have hy : 0 < (W.card : ℝ) := by exact_mod_cast hn.card_pos
  apply shellCubic I (fun i => ‖∑ a ∈ W, t i a‖) b.scale hh hl hy hr
    (fun _ _ => norm_nonneg _) _ (secondMoment b.one) h4
  calc
    _ ≤ ∑ _i ∈ I, (W.card : ℝ)^2 := by
      refine sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      simpa using (norm_sum_le_of_le W (b.unit i hi))
    _ ≤ D^2 * (W.card : ℝ)^2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right b.count (sq_nonneg _)

/-- Restore copies of a reduced ratio, with their coefficient weights. -/
theorem copies (J : Finset β) (I : Finset α) (red : β → α)
    (b : β → ℝ) (v : α → ℝ) (C : ℝ)
    (cover : ∀ j ∈ J, red j ∈ I)
    (mass : ∀ i ∈ I, (∑ j ∈ J with red j = i, b j) ≤ C)
    (pos : ∀ i ∈ I, 0 ≤ v i) :
    (∑ j ∈ J, b j * v (red j)) ≤ C * ∑ i ∈ I, v i := by
  rw [← sum_fiberwise_of_maps_to cover, mul_sum]
  apply sum_le_sum
  intro i hi
  refine le_trans (b := (∑ j ∈ J with red j = i, b j) * v i) ?_
    (mul_le_mul_of_nonneg_right (mass i hi) (pos i hi))
  rw [sum_mul]
  exact sum_le_sum fun j hj => by rw [(mem_filter.mp hj).2]

/-- Sum the blocks and divide by the energy. A is a coefficient/copy
    constant. The loss in the number of blocks is explicit. -/
theorem jointTest {δ : Type*} [DecidableEq δ]
    (W : Finset G) (J : Finset β) (T : Finset δ)
    (I : δ → Finset α) (red : β → α) (idx : β → δ)
    (t : α → G → ℂ) (b : β → ℝ) (D : δ → ℝ)
    {A L M H R V : ℝ}
    (hn : W.Nonempty) (hh : 0 < H) (hl : 1 ≤ L) (hr : 0 < R)
    (hm : 0 < M) (ha : 0 ≤ A)
    (e : (W.addEnergy W : ℝ) = (W.card : ℝ)*R^2)
    (cover : ∀ j ∈ J, idx j ∈ T)
    (inside : ∀ j ∈ J, red j ∈ I (idx j))
    (blocks : ∀ d ∈ T, Block W (I d) t (D d) H L)
    (sizes : ∀ d ∈ T, D d ≤ M)
    (mass : ∀ d ∈ T, ∀ i ∈ I d,
      (∑ j ∈ J with idx j = d ∧ red j = i, b j) ≤ A*M/D d)
    (lower : V^2 * (W.addEnergy W : ℝ) ≤
      ∑ j ∈ J, b j * ‖∑ a ∈ W, t (red j) a‖^3) :
    V^2 / M ≤ (T.card : ℝ)*(2*L*A) * max (√(H*W.card)/R) (M/R) := by
  have hL : 0 < L := by linarith
  have hy : 0 < (W.card : ℝ) := by exact_mod_cast hn.card_pos
  let Z := max (√(H*W.card)) M
  have bound (d : δ) (hd : d ∈ T) :
      (∑ j ∈ J with idx j = d, b j * ‖∑ a ∈ W, t (red j) a‖^3)
        ≤ (2*L*A)*M*W.card*R*Z := by
    have hD := (blocks d hd).scale
    have hb := (blocks d hd).estimate hn hh hl hr e
    have hcov : ∀ j ∈ J.filter (fun j => idx j = d), red j ∈ I d := by
      intro j hj
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      rw [← h2]
      exact inside j h1
    have hc := copies _ _ red b (fun i => ‖∑ a ∈ W, t i a‖^3) (A*M/D d) hcov
      (by intro i hi; rw [filter_filter]; exact mass d hd i hi) (by intros; positivity)
    refine hc.trans ?_
    have hmax : max (√(H*W.card)) (D d) ≤ Z := max_le_max le_rfl (sizes d hd)
    calc
      _ ≤ (A*M/D d) * (2*L*D d*(W.card : ℝ)*R*Z) := by
        exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hmax
          (by positivity))) (by positivity)
      _ = _ := by field_simp
  have main := lower
  rw [← sum_fiberwise_of_maps_to cover, e] at main
  have pay := main.trans (sum_le_sum bound)
  rw [sum_const, nsmul_eq_mul] at pay
  have hz : max (√(H*W.card)/R) (M/R) = Z/R := by
    unfold Z
    rcases le_total (√(H*W.card)) M with ht|ht
    · rw [max_eq_right ht, max_eq_right (div_le_div_of_nonneg_right ht hr.le)]
    · rw [max_eq_left ht, max_eq_left (div_le_div_of_nonneg_right ht hr.le)]
  rw [hz]
  apply (mul_le_mul_iff_left₀ (show 0 < M*(W.card : ℝ)*R^2 by positivity)).mp
  convert pay using 1 <;> field_simp

end GoldbachReview
