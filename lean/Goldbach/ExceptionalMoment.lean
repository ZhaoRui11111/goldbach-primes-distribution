import Exceptional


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


def heightCost : ℝ := 1+∑' j : ℤ, 1/(j:ℝ)^2

lemma heightCost_one : 1 ≤ heightCost :=
  le_add_of_nonneg_right (tsum_nonneg fun _ => by positivity)

lemma height_sum (S : Finset ℤ) :
    (∑ j ∈ S, 1/heightWeight j) ≤ heightCost := by
  have p : Summable (fun j : ℤ => 1/(j:ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  calc
    _ ≤ ∑ j ∈ insert 0 S, 1/heightWeight j :=
      sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (by intros; unfold heightWeight; positivity)
    _ = 1 + ∑ j ∈ S.erase 0, 1/heightWeight j := by
      rw [← insert_erase (mem_insert_self (0:ℤ) S),sum_insert (notMem_erase _ _)]
      simp [heightWeight]
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      refine le_trans ?_ (p.sum_le_tsum (S.erase 0) (fun _ _ => by positivity))
      refine sum_le_sum fun j hj => ?_
      have nz : (j:ℝ) ≠ 0 := by exact_mod_cast (mem_erase.mp hj).1
      apply one_div_le_one_div_of_le (sq_pos_of_ne_zero nz)
      unfold heightWeight
      nlinarith [abs_nonneg (j:ℝ),sq_abs (j:ℝ)]

omit [NeZero q] in
lemma height_inj (hq : q = 1) : Function.Injective (Prod.snd : Sample q → ℤ) := by
  subst q
  intro x y e
  apply Prod.ext _ e
  apply Additive.toMul.injective
  ext z
  simp [Subsingleton.elim z 1]

def exceptions (s : Finset ι) (k : ι → ℕ) (f : ι → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (W : Finset (Sample q)) :=
  W.filter (Dominated s k f hc)

def retained (s : Finset ι) (k : ι → ℕ) (f : ι → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (W : Finset (Sample q)) :=
  W.filter (fun z => ¬ Dominated s k f hc z)

lemma splitSamples (s : Finset ι) (k : ι → ℕ) (f : ι → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (W : Finset (Sample q)) :
    Disjoint (exceptions s k f hc W) (retained s k f hc W) ∧
    exceptions s k f hc W ∪ retained s k f hc W = W := by
  constructor
  · exact disjoint_left.mpr fun _ h t => (mem_filter.mp t).2 (mem_filter.mp h).2
  · exact filter_union_filter_not_eq _ _

theorem PrimeLayer.exception_moment {B : ℝ} (hc : ContDiff ℝ ∞ c.g)
    (r : PrimeLayer s v k f c W J X B h) (a : LogBudget X A) (ax : A ≤ X)
    (prod : (∏ j ∈ s, lengths k j) ≤ A*X)
    (b : WeightBudget c X A) (prim : ∀ z ∈ W, (ch z).IsPrimitive) :
    (∑ z ∈ exceptions s k f hc W, ‖boxCoeff s k f c X z‖^(31/16:ℝ)) ≤
      boxCost A ^ (31/16:ℝ) * heightCost := by
  let S := exceptions s k f hc W
  have ap := a.one
  have bp : 0 ≤ boxCost A := by
    have p : 0 < A := by linarith
    unfold boxCost
    positivity
  have facts (z : Sample q) (hz : z ∈ S) :
      q=1 ∧ ‖boxCoeff s k f c X z‖ ≤ boxCost A/heightWeight z.2 := by
    obtain ⟨m,e⟩ := mem_filter.mp hz
    exact r.exceptional a ax prod b m (prim z m) e
  rcases S.eq_empty_or_nonempty with empty|⟨x,hx⟩
  · rw [show exceptions s k f hc W = ∅ from empty,sum_empty]
    have hp := heightCost_one
    positivity
  have inj := height_inj (facts x hx).1
  calc
    _ ≤ ∑ z ∈ S, boxCost A^(31/16:ℝ) * (1/heightWeight z.2) := by
      refine sum_le_sum fun z hz => ?_
      have hp : 1 ≤ heightWeight z.2 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
      have t := rpow_le_rpow (norm_nonneg _) (facts z hz).2 (by norm_num : 0 ≤ (31/16:ℝ))
      have hs : heightWeight z.2 ≤ heightWeight z.2^(31/16:ℝ) := by
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hp (by norm_num : (1:ℝ) ≤ 31/16)
      rw [div_rpow bp (by linarith)] at t
      rw [← div_eq_mul_one_div (boxCost A^(31/16:ℝ)) (heightWeight z.2)]
      exact t.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hs)
    _ ≤ _ := by
      rw [← mul_sum,← sum_image (f:=fun j => 1/heightWeight j) inj.injOn]
      exact mul_le_mul_of_nonneg_left (height_sum _) (by positivity)

lemma logScale_le_eventually {K : ℝ} (kp : 1 ≤ K) :
    ∀ᶠ X : ℝ in atTop, logScale K X ≤ X := by
  have p : 0 < K := by linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound
      (show (0:ℝ) < 1/(2*K) by positivity)] with X x l t
  have xp : 0 < X := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos (log_pos x),abs_of_pos (rpow_pos_of_pos xp _)] at t
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)] at t
  calc
    _ ≤ (X^(1/4:ℝ))^4 := pow_le_pow_left₀ (by nlinarith) (by nlinarith) _
    _ = X := by rw [← rpow_mul_natCast xp.le]; norm_num

/-- Fixed powers of the logarithm also suffice for the exceptional part
    of any active box in the manuscript (product at most 3 * 2^10 * X).
    Neither the height window nor the layer budget occurs in the cost. -/
theorem exceptional_log (ι : Type*) (hc : ContDiff ℝ ∞ c.g) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ {q J : ℕ} [NeZero q] {s : Finset ι} {k : ι → ℕ} {v : ι → ℝ}
      {f : ι → ArithmeticFunction ℝ} {h B : ℝ} {W : Finset (Sample q)},
    PrimeLayer s v k f c W J X B h → (∀ z ∈ W, (ch z).IsPrimitive) →
    (∏ i ∈ s, lengths k i) ≤ 3072*X →
    (∀ z ∈ exceptions s k f hc W, q = 1 ∧
      ‖boxCoeff s k f c X z‖ ≤ boxCost (logScale K X) / heightWeight z.2) ∧
    (∑ z ∈ exceptions s k f hc W, ‖boxCoeff s k f c X z‖^(31/16:ℝ)) ≤
      boxCost (logScale K X)^(31/16:ℝ) * heightCost := by
  obtain ⟨K,p,u⟩ := cutoffLogBudget hc
  refine ⟨K,p,?_⟩
  filter_upwards [eventually_gt_atTop 1,logScale_le_eventually p] with X x ax
  obtain ⟨a,b⟩ := u X x
  intro q J inst s k v f h B W r prim size
  have prod : (∏ j ∈ s, lengths k j) ≤ logScale K X*X :=
    size.trans (mul_le_mul_of_nonneg_right (by linarith [a.big]) (by linarith))
  refine ⟨?_,r.exception_moment hc a ax prod b prim⟩
  intro z hz
  obtain ⟨m,e⟩ := mem_filter.mp hz
  exact r.exceptional a ax prod b m (prim z m) e

end
end GoldbachReview
