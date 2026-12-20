import SingleFourth


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open scoped ArithmeticFunction.zeta

variable {ι : Type*} {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {s : Finset ι}
  {v : ι → ℝ} {k : ι → ℕ} {f : ι → ArithmeticFunction ℝ} {c : Cutoff}
  {X h A : ℝ}


def boxCoeff (s : Finset ι) (k : ι → ℕ) (f : ι → ArithmeticFunction ℝ) (c : Cutoff)
    (X : ℝ) (z : Sample q) : ℂ :=
  e (-(z.2:ℝ)*log (∏ i ∈ s, lengths k i)/32) *
    (∏ i ∈ s, (packets c f k i).eval z) / (X:ℂ)

def heightWeight (j : ℤ) : ℝ := (1+|(j:ℝ)|)^2
def boxCost (A : ℝ) := (2*A^10)^10*A

def Dominated (s : Finset ι) (k : ι → ℕ) (f : ι → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (z : Sample q) : Prop :=
  ∃ i ∈ s, (f i = (ζ : ArithmeticFunction ℝ) ∨ f i = ArithmeticFunction.log) ∧
    ‖(packets c f k i).eval z‖ ≤ 2*‖zeroTerm hc (k i) (f i) z‖

variable {B : ℝ}

lemma box_lengths (a : LogBudget X A) (ax : A ≤ X) (prod : (∏ j ∈ s, lengths k j) ≤ A*X)
    {i : ι} (hi : i ∈ s) : lengths k i ≤ X^2 := by
  have one (j : ι) : 1 ≤ lengths k j := one_le_pow₀ (by norm_num)
  have t : lengths k i ≤ ∏ j ∈ s, lengths k j := by
    simpa using prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.mpr hi)
      (fun j _ => le_trans zero_le_one (one j)) (fun j _ _ => one j)
  rw [sq]
  exact (t.trans prod).trans (mul_le_mul_of_nonneg_right ax (by linarith [a.scale]))

omit [NeZero q] in
theorem PrimeLayer.packet_trivial (r : PrimeLayer s v k f c W J X B h)
    (a : LogBudget X A) (ax : A ≤ X) (prod : (∏ j ∈ s, lengths k j) ≤ A*X)
    {i : ι} (hi : i ∈ s) (z : Sample q) :
    ‖(packets c f k i).eval z‖ ≤ (2*A^10)*lengths k i := by
  have t := inputFactors (k:=k) q c a r.small r.kind
    (fun _ hj => box_lengths a ax prod hj)
  have coeff : 1+2*log X ≤ A := by linarith [a.logs,log_pos a.scale]
  have ap := a.one
  have p : 0 ≤ A := by linarith
  have n : ((packets c f k i).I.card:ℝ) ≤ 2*lengths k i := by
    have card := card_le_card (filter_subset (fun m => c.piece (f i) (k i) m ≠ 0)
      (Icc 1 (2*2^(k i))))
    rw [Nat.card_Icc,Nat.add_sub_cancel] at card
    unfold lengths packets Cutoff.packet
    exact_mod_cast card
  unfold Poly.eval
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ (packets c f k i).I, A := by
      refine sum_le_sum fun m hm => ?_
      rw [norm_mul,phase,wave,norm_mul,norm_e,mul_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((ch z).norm_le_one _)).trans
        ((t.coeff i hi m hm).trans coeff)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul n (le_self_pow₀ ap (by decide : (10:ℕ) ≠ 0)) p
        (by unfold lengths; positivity)).trans_eq (by ring)

theorem PrimeLayer.exceptional {hc : ContDiff ℝ ∞ c.g}
    (r : PrimeLayer s v k f c W J X B h) (a : LogBudget X A) (ax : A ≤ X)
    (prod : (∏ j ∈ s, lengths k j) ≤ A*X) (b : WeightBudget c X A) {z : Sample q} (hz : z ∈ W)
    (prim : (ch z).IsPrimitive) (ex : Dominated s k f hc z) :
    q = 1 ∧ ‖boxCoeff s k f c X z‖ ≤ boxCost A / heightWeight z.2 := by
  obtain ⟨i,hi,kind,small⟩ := ex
  constructor
  · by_contra hq
    rw [zeroTerm,zero_mode prim hq,norm_zero,mul_zero] at small
    exact (r.vpos i hi).not_ge ((r.large i hi z hz).trans small)
  have size := box_lengths a ax prod hi
  obtain ⟨R,l,⟨w⟩⟩ := b (k i) (f i) kind size
  have u := (zeroTerm_decay hc w z prim).trans
    (show (2:ℝ)^(k i)*(2097152*R)/(1+|(z.2:ℝ)|)^2 ≤
      lengths k i*A^10/heightWeight z.2 by
      have := cost_bound l a.one
      unfold lengths heightWeight
      gcongr)
  have hp : 0 < heightWeight z.2 := by unfold heightWeight; positivity
  have xp : 0 < X := by linarith [a.scale]
  have ap : 1 ≤ A := a.one
  have a₁ : 1 ≤ 2*A^10 := by linarith [one_le_pow₀ ap (n:=10)]
  have p : 0 < A := by linarith
  have d : ‖(packets c f k i).eval z‖*heightWeight z.2 ≤ 2*A^10*lengths k i := by
    have g := (le_div_iff₀ hp).mp u
    linarith [mul_le_mul_of_nonneg_right small hp.le]
  have all : (∏ j ∈ s, ‖(packets c f k j).eval z‖)*heightWeight z.2 ≤ boxCost A*X := by
    calc
      _ ≤ ∏ j ∈ s, (2*A^10)*lengths k j := by
        rw [← prod_erase_mul _ _ hi,← prod_erase_mul s
          (fun j => 2*A^10*lengths k j) hi]
        rw [mul_assoc]
        exact mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun j hj => r.packet_trivial a ax prod (mem_of_mem_erase hj) z)) d
          (mul_nonneg (norm_nonneg _) hp.le) (by unfold lengths; positivity)
      _ ≤ _ := by
        rw [prod_mul_distrib,prod_const,boxCost,mul_assoc]
        exact mul_le_mul (pow_le_pow_right₀ a₁ r.small) prod
          (by unfold lengths; positivity) (by positivity)
  rw [boxCoeff,norm_div,norm_mul,norm_e,one_mul,Complex.norm_real,Real.norm_of_nonneg xp.le,
    norm_prod,div_le_div_iff₀ xp hp]
  exact all

end
end GoldbachReview
