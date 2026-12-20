import G06Oscillation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # 07　卷积盒与高度层

从实际系数分解出有限样本，分别处理例外项和标准截断。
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
open Filter
open scoped ArithmeticFunction.zeta

section

/-! ### Exceptional -/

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

section

/-! ### ExceptionalMoment -/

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

end

section

/-! ### ProcessedLayers -/

variable {ι : Type*} {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {s : Finset ι}
  {v : ι → ℝ} {k : ι → ℕ} {f : ι → ArithmeticFunction ℝ} {c : Cutoff}
  {X h A : ℝ}

omit [NeZero q] in
lemma PrimeLayer.restrict (r : PrimeLayer s v k f c W J X A h)
    {T : Finset (Sample q)} (sub : T ⊆ W) (ne : T.Nonempty) :
    PrimeLayer s v k f c T J X A h :=
  ⟨r.small,r.kind,ne,r.j1,fun z hz => r.heights z (sub hz),r.vpos,
    fun i hi z hz => r.large i hi z (sub hz),r.prod,r.height,r.pos,r.bandLo,r.bandHi⟩

/-- No smooth moment or Fourier bound is assumed of a layer. The two
    disjoint parts together cover the original samples. -/
def processedLayers (ι : Type*) (hc : ContDiff ℝ ∞ c.g) (X δ θ ν σ : ℝ) : Prop :=
  ∀ {q J : ℕ} [NeZero q] {s : Finset ι} {k : ι → ℕ} {v : ι → ℝ}
    {f : ι → ArithmeticFunction ℝ} {h : ℝ} {W : Finset (Sample q)},
    PrimeLayer s v k f c W J X (X^δ) h → (∀ z ∈ W, (ch z).IsPrimitive) →
    (∀ z ∈ exceptions s k f hc W, q = 1 ∧
      ‖boxCoeff s k f c X z‖ ≤ boxCost (X^δ) / heightWeight z.2) ∧
    (∑ z ∈ exceptions s k f hc W, ‖boxCoeff s k f c X z‖^(31/16:ℝ)) ≤
      boxCost (X^δ)^(31/16:ℝ) * heightCost ∧
    ∀ T ⊆ retained s k f hc W, T.Nonempty → layerSaving s v (lengths k) T X h θ ν σ

theorem processLayers (hc : ContDiff ℝ ∞ c.g) {δ θ ν σ : ℝ}
    (a : Allowance X (X^δ)) (b : WeightBudget c X (X^δ))
    (layers : poissonLayers ι X δ θ ν σ) : processedLayers ι hc X δ θ ν σ := by
  intro q J inst s k v f h W r prim
  have ax : X^δ ≤ X := by linarith [a.big,a.budget]
  refine ⟨?_,r.exception_moment hc a.logsOnly ax r.prod b prim,?_⟩
  · intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    exact r.exceptional a.logsOnly ax r.prod b m (prim z m) e
  intro T sub ne
  have t : T ⊆ W := sub.trans (filter_subset _ _)
  have u := r.restrict t ne
  apply layers hc u
  apply b.regular a u (fun z hz => prim z (t hz))
  intro _ i hi kind z hz
  have good := (mem_filter.mp (sub hz)).2
  exact (lt_of_not_ge fun bad => good ⟨i,hi,kind,bad⟩).le

/-- One explicit cutoff works for both levels and all X. -/
def standardCutoff : Cutoff where
  g x := Real.smoothTransition (2-x)
  low x hx := Real.smoothTransition.one_of_one_le (by linarith)
  high x hx := Real.smoothTransition.zero_of_nonpos (by linarith)
  bounds _ := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem standardCutoff_smooth : ContDiff ℝ ∞ standardCutoff.g :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

end

section
open MeasureTheory

/-! ### BoxIndex -/

/-- A dyadic index for each slot in a finite convolution. -/
abbrev Indices (s : Finset ℕ) := ∀ i : ℕ, i ∈ s → ℕ
def indexSet (s : Finset ℕ) (L : ℕ) : Finset (Indices s) :=
  s.pi (fun _ => range (L+1))
def extendIndex {s : Finset ℕ} (u : Indices s) (i : ℕ) : ℕ :=
  if hi : i ∈ s then u i hi else 0

lemma indexSet_card (s : Finset ℕ) (L : ℕ) : (indexSet s L).card = (L+1)^s.card := by
  simp [indexSet,card_pi]

def slots (r : ℕ) := range (2*r+2)
def ingredients (U r i : ℕ) : ArithmeticFunction ℝ :=
  if i = 0 then ArithmeticFunction.log else
    if i ≤ r+1 then cutMu U else (ζ : ArithmeticFunction ℝ)

lemma ingredients_kind (U r i : ℕ) : InputKind U (ingredients U r i) := by
  unfold ingredients InputKind
  split_ifs <;> simp

lemma slots_small {r : ℕ} (hr : r < 5) : (slots r).card ≤ 10 := by
  rw [slots,card_range]
  omega

def boxArith (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :=
  ∏ i ∈ s, c.piece (f i) (k i)

lemma boxDistribute (s : Finset ℕ) (L : ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :
    (∏ i ∈ s, c.total L (f i)) =
    ∑ u ∈ indexSet s L, boxArith s (extendIndex u) f c := by
  unfold Cutoff.total indexSet
  rw [prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [boxArith,← prod_attach s]
  refine prod_congr rfl fun i _ => ?_
  rw [extendIndex,dite_eq_left i.property]

def column (c : Cutoff) (L U r : ℕ) :=
  ∑ u ∈ indexSet (slots r) L, boxArith (slots r) (extendIndex u) (ingredients U r) c

theorem column_eq (c : Cutoff) (L U : ℕ) {r : ℕ} (hr : r < 5) :
    column c L U r = (c.total L (cutMu U))^(r+1) *
      (c.total L (ζ : ArithmeticFunction ℝ))^r * c.total L ArithmeticFunction.log := by
  rw [column,← boxDistribute]
  interval_cases r <;>
    norm_num [slots,prod_range_succ,ingredients] <;> ring

/-- The five coefficients are outside the convolution sums. -/
theorem boxes_eq (c : Cutoff) (L U : ℕ) :
    c.expansion L U = 5*column c L U 0 - 10*column c L U 1 +
      10*column c L U 2 - 5*column c L U 3 + column c L U 4 := by
  rw [column_eq c L U (by decide : 0 < 5), column_eq c L U (by decide : 1 < 5),
    column_eq c L U (by decide : 2 < 5),column_eq c L U (by decide : 3 < 5),
    column_eq c L U (by decide : 4 < 5)]
  unfold Cutoff.expansion
  ring

theorem fiveColumns {G : Type*} [AddCommGroup G] (T : ArithmeticFunction ℝ →+ G)
    (c : Cutoff) (L U : ℕ) :
    T (c.expansion L U) = 5 • T (column c L U 0) - 10 • T (column c L U 1) +
      10 • T (column c L U 2) - 5 • T (column c L U 3) + T (column c L U 4) := by
  rw [boxes_eq]
  simp only [map_add,map_sub,← map_nsmul]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]

/-! ### ActiveBoxes -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

def volumeScale (s : Finset ℕ) (k : ℕ → ℕ) := ∏ i ∈ s, lengths k i
def Active (s : Finset ℕ) (k : ℕ → ℕ) (X η : ℝ) :=
  η*X ≤ 1024*volumeScale s k ∧ volumeScale s k ≤ 3072*X

lemma volume_one (s : Finset ℕ) (k : ℕ → ℕ) : 1 ≤ volumeScale s k :=
  one_le_prod₀ (fun _ _ => one_le_pow₀ (by norm_num))

lemma box_support (nz : boxArith s k f c n ≠ 0) :
    volumeScale s k ≤ 2^s.card * (n:ℝ) ∧ (n:ℝ) ≤ 2^s.card * volumeScale s k := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp [boxArith,ArithmeticFunction.one_apply] at nz
    simp [volumeScale,nz]
  | @insert i s hi ih =>
    rw [boxArith,prod_insert hi,ArithmeticFunction.mul_apply] at nz
    obtain ⟨⟨a,b⟩,hm,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
    have hab : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hm).1
    have ha : c.weight (k i) a ≠ 0 :=
      left_ne_zero_of_mul (show c.weight (k i) a * f i a ≠ 0 from left_ne_zero_of_mul ne)
    obtain ⟨l,u⟩ := c.support ha
    obtain ⟨v,w⟩ := ih (right_ne_zero_of_mul ne)
    have p : 0 ≤ volumeScale s k := zero_le_one.trans (volume_one _ _)
    have av : lengths k i ≤ 2*(a:ℝ) := by unfold lengths; linarith
    rw [show volumeScale (insert i s) k = lengths k i * volumeScale s k from prod_insert hi,
      card_insert_of_notMem hi,← hab,Nat.cast_mul,pow_succ]
    constructor
    · exact (mul_le_mul av v p (by positivity)).trans_eq (by ring)
    · exact (mul_le_mul u w (by positivity) (by positivity)).trans_eq (by unfold lengths; ring)

lemma box_active (hs : s.card ≤ 10) (lo : η*X ≤ n) (up : (n:ℝ) ≤ 3*X)
    (nz : boxArith s k f c n ≠ 0) : Active s k X η := by
  obtain ⟨l,u⟩ := box_support nz
  have p : (2:ℝ)^s.card ≤ 1024 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs).trans (by norm_num)
  exact ⟨lo.trans (u.trans (mul_le_mul_of_nonneg_right p
    (zero_le_one.trans (volume_one _ _)))),
    l.trans ((mul_le_mul_of_nonneg_right p (Nat.cast_nonneg n)).trans (by linarith))⟩

def activeSet (s : Finset ℕ) (L : ℕ) (X η : ℝ) :=
  (indexSet s L).filter fun u => Active s (extendIndex u) X η

lemma active_count (hs : s.card ≤ 10) (L : ℕ) (X η : ℝ) :
    (activeSet s L X η).card ≤ (L+1)^10 := by
  refine (card_filter_le ..).trans ?_
  rw [indexSet_card]
  exact Nat.pow_le_pow_right (by omega) hs

def depth (X : ℝ) := Nat.log 2 ⌊3*X⌋₊ + 1

lemma depth_enough (x : 0 < X) : 3*X ≤ (2:ℝ)^depth X := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊3*X⌋₊
  rw [Nat.floor_lt (by positivity)] at h
  exact h.le.trans_eq (by push_cast; rfl)

lemma depth_bound (x : 1 < X) : (depth X : ℝ)+1 ≤ 8*(1+log X) := by
  have xp : 0 < X := by linarith
  have n : ⌊3*X⌋₊ ≠ 0 := Nat.ne_of_gt ((Nat.one_le_floor_iff _).mpr (by linarith))
  have h : (2:ℝ)^Nat.log 2 ⌊3*X⌋₊ ≤ 3*X := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast Nat.pow_log_le_self 2 n
  have t := log_le_log (by positivity) h
  rw [log_pow,log_mul (by norm_num) xp.ne'] at t
  unfold depth
  push_cast
  have g : 0 ≤ (Nat.log 2 ⌊3*X⌋₊:ℝ) := by positivity
  nlinarith [log_two_gt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),log_pos x]

theorem active_count_log (hs : s.card ≤ 10) (x : 1 < X) (η : ℝ) :
    ((activeSet s (depth X) X η).card:ℝ) ≤ (8*(1+log X))^10 := by
  refine (Nat.cast_le.mpr (active_count hs (depth X) X η)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (depth_bound x) _

end

section
open MeasureTheory

/-! ### WeightedBoxes -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

def weightedSum (N : ℕ) (w : ℕ → ℂ) : ArithmeticFunction ℝ →+ ℂ where
  toFun a := ∑ n ∈ Icc 1 N, (a n:ℂ)*w n
  map_zero' := by simp
  map_add' a b := by simp [_root_.add_apply,add_mul,sum_add_distrib]

lemma weightedSum_apply (N : ℕ) (w : ℕ → ℂ) (a : ArithmeticFunction ℝ) :
    weightedSum N w a = ∑ n ∈ Icc 1 N, (a n:ℂ)*w n := rfl

def boxWindow (X η : ℝ) (w : ℕ → ℂ) :=
  ∀ n : ℕ, w n ≠ 0 → η*X ≤ n ∧ (n:ℝ) ≤ 3*X

lemma active_only (hs : s.card ≤ 10) {w : ℕ → ℂ} (hw : boxWindow X η w) (N : ℕ)
    (nz : weightedSum N w (boxArith s k f c) ≠ 0) : Active s k X η := by
  obtain ⟨n,_,hn⟩ := exists_ne_zero_of_sum_ne_zero (show
    ∑ n ∈ Icc 1 N, (boxArith s k f c n:ℂ)*w n ≠ 0 from nz)
  obtain ⟨l,u⟩ := hw n (right_ne_zero_of_mul hn)
  apply box_active (f:=f) (c:=c) hs l u
  intro e
  simp [e] at hn

def muCut (X : ℝ) := ⌊(3*X)^(1/5:ℝ)⌋₊

def boxColumn (X η : ℝ) (w : ℕ → ℂ) (c : Cutoff) (r : ℕ) :=
  ∑ u ∈ activeSet (slots r) (depth X) X η,
    weightedSum ⌊3*X⌋₊ w (boxArith (slots r) (extendIndex u) (ingredients (muCut X) r) c)

lemma active_column {w : ℕ → ℂ} (hw : boxWindow X η w) (c : Cutoff) (hr : r < 5) :
    weightedSum ⌊3*X⌋₊ w (column c (depth X) (muCut X) r) = boxColumn X η w c r := by
  rw [column,map_sum,boxColumn,activeSet]
  exact (sum_filter_of_ne (fun u _ h => active_only (slots_small hr) hw _ h)).symm

/-- The same expansion works with an arbitrary complex test, including
    characters, additive phases and a cutoff on the product variable. -/
theorem mangoldtBoxes (x : 0 < X) {w : ℕ → ℂ} (hw : boxWindow X η w) (c : Cutoff) :
    (∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ)*w n) =
      5*boxColumn X η w c 0 - 10*boxColumn X η w c 1 + 10*boxColumn X η w c 2 -
      5*boxColumn X η w c 3 + boxColumn X η w c 4 := by
  refine Eq.trans (b := weightedSum ⌊3*X⌋₊ w (c.expansion (depth X) (muCut X))) ?_ ?_
  · rw [weightedSum_apply]
    refine sum_congr rfl fun n hn => ?_
    have u := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans
      (Nat.floor_le (by positivity : 0 ≤ 3*X))
    rw [c.dyadicIdentity x u (depth_enough x),muCut]
  · rw [fiveColumns,active_column hw c (by decide : 0 < 5),
      active_column hw c (by decide : 1 < 5),active_column hw c (by decide : 2 < 5),
      active_column hw c (by decide : 3 < 5),active_column hw c (by decide : 4 < 5)]
    norm_num [nsmul_eq_mul]

end

section
open MeasureTheory

/-! ### BoxTransform -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

variable {q N : ℕ}

def sampleTransform (N : ℕ) (z : Sample q) := weightedSum N (fun m => phase q m z)

lemma divisor_rectangle (hn : n ∈ Icc 1 N) :
    ((Icc 1 N ×ˢ Icc 1 N).filter fun v => factorPair v ≤ N).filter
      (fun v => factorPair v = n) = n.divisorsAntidiagonal := by
  apply Finset.ext
  rintro ⟨a,b⟩
  obtain ⟨l,u⟩ := mem_Icc.mp hn
  constructor
  · intro h
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp h).2,by omega⟩
  intro h
  have e : a*b = n := (Nat.mem_divisorsAntidiagonal.mp h).1
  have a1 : 1 ≤ a := Nat.pos_of_ne_zero (by intro h; simp [h] at e; omega)
  have b1 : 1 ≤ b := Nat.pos_of_ne_zero (by intro h; simp [h] at e; omega)
  have ha := Nat.le_mul_of_pos_right a b1
  have hb := Nat.le_mul_of_pos_left b a1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨a1,ha.trans (e.le.trans u)⟩, mem_Icc.mpr ⟨b1,hb.trans (e.le.trans u)⟩⟩,
    e.le.trans u⟩,e⟩

lemma sample_mul (a b : ArithmeticFunction ℝ) (z : Sample q)
    (fits : ∀ i j : ℕ, a i ≠ 0 → b j ≠ 0 → i*j ≤ N) :
    sampleTransform N z (a*b) = sampleTransform N z a * sampleTransform N z b := by
  let D := Icc 1 N
  let R := (D ×ˢ D).filter fun v => factorPair v ≤ N
  let g (v : ℕ × ℕ) := (a v.1:ℂ) * phase q v.1 z * ((b v.2:ℂ) * phase q v.2 z)
  have m : ∀ v ∈ R, factorPair v ∈ D := by
    intro v hv
    obtain ⟨p,h⟩ := mem_filter.mp hv
    obtain ⟨u,w⟩ := mem_product.mp p
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp u).1 (mem_Icc.mp w).1,h⟩
  change (∑ n ∈ D, ((a*b) n:ℂ) * phase q n z) =
    (∑ n ∈ D, (a n:ℂ)*phase q n z) * ∑ n ∈ D, (b n:ℂ)*phase q n z
  rw [sum_mul_sum,← sum_product']
  change _ = ∑ v ∈ D ×ˢ D, g v
  have eq : (∑ v ∈ R, g v) = ∑ v ∈ D ×ˢ D, g v := by
    refine sum_filter_of_ne fun v _ h => fits _ _ ?_ ?_
    · intro e
      simp [g,e] at h
    · intro e
      simp [g,e] at h
  rw [← eq,← sum_fiberwise_of_maps_to m]
  refine sum_congr rfl fun n hn => ?_
  rw [show (R.filter fun v => factorPair v = n) = n.divisorsAntidiagonal from
    divisor_rectangle hn,ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨e,p⟩ := Nat.mem_divisorsAntidiagonal.mp hv
  have i : 0 < v.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (show v.1*v.2 ≠ 0 by rw [e]; exact p))
  have j : 0 < v.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (show v.1*v.2 ≠ 0 by rw [e]; exact p))
  rw [← e,phase_mul i j,Complex.ofReal_mul]
  unfold g
  ring

lemma sample_piece (a : ArithmeticFunction ℝ) (j : ℕ) (c : Cutoff) (z : Sample q)
    (h : (2:ℝ)*2^j ≤ N) :
    sampleTransform N z (c.piece a j) = (c.packet a j).eval z := by
  have t : 2*2^j ≤ N := by exact_mod_cast h
  have sub : (c.packet a j).I ⊆ Icc 1 N :=
    fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,
      (mem_Icc.mp (mem_filter.mp hn).1).2.trans t⟩
  unfold sampleTransform Poly.eval
  rw [weightedSum_apply]
  symm
  refine sum_subset_zero_on_sdiff sub ?_ (fun n _ => rfl)
  intro n hn
  have e := c.packet_exact a j n
  rw [ite_eq_right (mem_sdiff.mp hn).2] at e
  rw [← e,zero_mul]

def boxCap (s : Finset ℕ) (k : ℕ → ℕ) := (2:ℝ)^s.card * volumeScale s k

lemma cap_ge (s : Finset ℕ) (k : ℕ → ℕ) : 1 ≤ boxCap s k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (volume_one _ _)

lemma cap_insert {i : ℕ} (hi : i ∉ s) (k : ℕ → ℕ) :
    boxCap (insert i s) k = 2*2^(k i)*boxCap s k := by
  unfold boxCap volumeScale lengths
  rw [prod_insert hi,card_insert_of_notMem hi,pow_succ]
  ring

theorem box_transform (z : Sample q) (h : boxCap s k ≤ N) :
    sampleTransform N z (boxArith s k f c) = ∏ i ∈ s, (packets c f k i).eval z := by
  induction s using Finset.induction_on with
  | empty =>
    have n1 : 1 ≤ N := by exact_mod_cast ((cap_ge _ _).trans h)
    rw [sampleTransform,weightedSum_apply,boxArith,prod_empty,prod_empty,
      sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,n1⟩)]
    · simp [phase_one]
    · intro n _ ne
      simp [ne]
  | @insert i s hi ih =>
    rw [cap_insert hi] at h
    have lo : 1 ≤ 2*(2:ℝ)^(k i) := one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by norm_num))
    have p := cap_ge s k
    have hu := (le_mul_of_one_le_right (by linarith) p).trans h
    have hv := (le_mul_of_one_le_left (by linarith) lo).trans h
    rw [prod_insert hi,show boxArith (insert i s) k f c =
      c.piece (f i) (k i)*boxArith s k f c from prod_insert hi]
    have fits : ∀ a b : ℕ, c.piece (f i) (k i) a ≠ 0 → boxArith s k f c b ≠ 0 → a*b ≤ N := by
      intro a b ha hb
      have t := (c.support (j:=k i) (n:=a) (left_ne_zero_of_mul
        (show c.weight (k i) a * f i a ≠ 0 from ha))).2
      have g := mul_le_mul t (box_support hb).2 (Nat.cast_nonneg b) (by positivity)
      exact_mod_cast g.trans h
    rw [sample_mul _ _ _ fits,sample_piece (f i) (k i) c z hu,ih hv]
    rfl

end

section
open MeasureTheory

/-! ### LogKernel -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

variable {q N : ℕ}

/-- A fixed smooth window in y=log(v)/32, equal to one on
    [2^(-10),2^10] in v and supported strictly inside (2^(-11),2^11). -/
def logWindow (y : ℝ) :=
  Real.smoothTransition (21 - 64*y/log 2) * Real.smoothTransition (21 + 64*y/log 2)

lemma logWindow_smooth : ContDiff ℝ ∞ logWindow := by
  unfold logWindow
  fun_prop

lemma logWindow_one {y : ℝ} (h : |32*y| ≤ 10*log 2) : logWindow y = 1 := by
  have p : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨u,v⟩ := _root_.abs_le.mp h
  have l : 64*y/log 2 ≤ 20 := (div_le_iff₀ p).mpr (by linarith)
  have r : -20 ≤ 64*y/log 2 := (le_div_iff₀ p).mpr (by linarith)
  unfold logWindow
  rw [smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith),mul_one]

lemma logWindow_off {y : ℝ} (h : 21*log 2 ≤ |64*y|) : logWindow y = 0 := by
  have p : 0 < log 2 := log_pos (by norm_num)
  unfold logWindow
  rcases le_total 0 (64*y) with h₁|h₁
  · rw [abs_of_nonneg h₁] at h
    have t := (le_div_iff₀ p).mpr h
    rw [smoothTransition.zero_of_nonpos (by linarith),zero_mul]
  · rw [abs_of_nonpos h₁] at h
    have t : 64*y/log 2 ≤ -21 := (div_le_iff₀ p).mpr (by linarith)
    rw [smoothTransition.zero_of_nonpos (show 21+64*y/log 2 ≤ 0 by linarith),mul_zero]

def logTest (w : ℝ → ℂ) (X W y : ℝ) : ℂ :=
  (logWindow y:ℂ) * w (W*Real.exp (32*y)/X)

lemma logTest_support (w : ℝ → ℂ) (X W : ℝ) {y : ℝ} (h : 1/2 ≤ |y|) :
    logTest w X W y = 0 := by
  rw [logTest,logWindow_off,Complex.ofReal_zero,zero_mul]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]
  linarith [log_two_lt_d9]

lemma logTest_compact (w : ℝ → ℂ) (X W : ℝ) : HasCompactSupport (logTest w X W) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=-(1/2:ℝ)) (b:=1/2))
  intro y hy
  exact logTest_support w X W (le_of_not_gt fun e => hy (_root_.abs_le.mp e.le))

lemma logTest_smooth {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X W : ℝ) :
    ContDiff ℝ ∞ (logTest w X W) := by
  have l : ContDiff ℝ ∞ (fun y => (logWindow y:ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun _ => complex_lift logWindow_smooth.contDiffAt
  exact l.mul (hw.comp (by fun_prop : ContDiff ℝ ∞ (fun y : ℝ => W*Real.exp (32*y)/X)))

def logSchwartz {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X W : ℝ) : 𝓢(ℝ,ℂ) :=
  (logTest_compact w X W).toSchwartzMap (logTest_smooth hw X W)

def boxKernel {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) :=
  (𝓕 (logSchwartz hw X W)) j

theorem log_reconstruct {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X W : ℝ)
    {y : ℝ} (h : |32*y| ≤ 10*log 2) :
    HasSum (fun j : ℤ => boxKernel hw X W j * e (j*y)) (w (W*Real.exp (32*y)/X)) := by
  let F := logSchwartz hw X W
  have g := (wave_summable F y).hasSum
  rw [← F.tsum_eq_tsum_fourier,tsum_eq_single 0] at g
  · simp only [unit_wave,Int.cast_zero,add_zero] at g
    change HasSum _ (logTest w X W y) at g
    rw [logTest,logWindow_one h,Complex.ofReal_one,one_mul] at g
    exact g
  · intro j hj
    apply logTest_support
    have hy := _root_.abs_le.mp h
    rcases lt_or_gt_of_ne hj with l|l
    · have v : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      exact le_trans (by linarith [log_two_lt_d9]) (neg_le_abs _)
    · have v : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      exact le_trans (by linarith [log_two_lt_d9]) (le_abs_self _)

lemma box_log (hs : s.card ≤ 10) (hn : 0 < n)
    (a : boxArith s k f c n ≠ 0) :
    |log (n:ℝ) - log (volumeScale s k)| ≤ 10*log 2 := by
  have np : 0 < (n:ℝ) := by positivity
  have p : 0 < volumeScale s k := zero_lt_one.trans_le (volume_one _ _)
  obtain ⟨u,v⟩ := box_support a
  have r := log_le_log p u
  have t := log_le_log np v
  rw [log_mul (by positivity) np.ne', log_pow] at r
  rw [log_mul (by positivity) p.ne', log_pow] at t
  have b : (s.card:ℝ)*log 2 ≤ 10*log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (log_pos (by norm_num)).le
  exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩

lemma box_series_term {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X : ℝ) (hs : s.card ≤ 10)
    (χ : DirichletCharacter ℂ q) (hn : 0 < n) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) :
    HasSum (fun j : ℤ => (boxArith s k f c n:ℂ) * phase q n (Additive.ofMul χ,j) *
      e (-(j:ℝ)*log (volumeScale s k)/32) * boxKernel hw X (volumeScale s k) j)
      ((boxArith s k f c n:ℂ)*(χ n * w (n/X))) := by
  by_cases nz : boxArith s k f c n = 0
  · simp [nz,hasSum_zero]
  let W := volumeScale s k
  have wp : 0 < W := zero_lt_one.trans_le (volume_one _ _)
  have np : 0 < (n:ℝ) := by positivity
  let y := (log (n:ℝ) - log W)/32
  have yb : |32*y| ≤ 10*log 2 := by
    rw [show 32*y = log (n:ℝ) - log W by unfold y; ring]
    exact box_log hs hn nz
  have et : W*Real.exp (32*y) = n := by
    rw [show 32*y = log (n:ℝ) - log W by unfold y; ring,
      exp_sub,exp_log np,exp_log wp]
    field_simp
  have a := log_reconstruct hw X W yb
  rw [et] at a
  refine ((a.mul_left (χ n)).mul_left (boxArith s k f c n:ℂ)).congr_fun fun j => ?_
  have pe : e (j*y) = e (log (n:ℝ)/32*j) * e (-(j:ℝ)*log W/32) := by
    rw [← e_add]
    congr 1
    unfold y
    ring
  rw [pe]
  change (boxArith s k f c n:ℂ) * (χ n * e (log (n:ℝ)/32*j)) *
    e (-(j:ℝ)*log W/32) * boxKernel hw X W j = _
  ring

end

section
open MeasureTheory

/-! ### BoxSeries -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

variable {q N : ℕ}

def twistTest (χ : DirichletCharacter ℂ q) (w : ℝ → ℂ) (X : ℝ) (n : ℕ) :=
  χ n * w (n/X)

def RealWindow (η : ℝ) (w : ℝ → ℂ) : Prop :=
  ∀ t, w t ≠ 0 → η ≤ t ∧ t ≤ 3

lemma RealWindow.twist {w : ℝ → ℂ} (v : RealWindow η w) (x : 0 < X)
    (χ : DirichletCharacter ℂ q) : boxWindow X η (twistTest χ w X) := by
  intro n h
  obtain ⟨l,u⟩ := v _ (right_ne_zero_of_mul h)
  exact ⟨(le_div_iff₀ x).mp l,(div_le_iff₀ x).mp u⟩

lemma weighted_extend {w : ℕ → ℂ} (hw : boxWindow X η w) (a : ArithmeticFunction ℝ)
    (h : ⌊3*X⌋₊ ≤ N) :
    weightedSum N w a = weightedSum ⌊3*X⌋₊ w a := by
  rw [weightedSum_apply,weightedSum_apply]
  symm
  refine sum_subset (Icc_subset_Icc_right h) ?_
  intro n hn ne
  have e : w n = 0 := by
    by_contra b
    exact ne (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_floor (hw n b).2⟩)
  rw [e,mul_zero]

def modeCoeff (χ : DirichletCharacter ℂ q) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (X : ℝ) (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (j : ℤ) :=
  boxCoeff s k f c X (Additive.ofMul χ,j) * boxKernel hw X (volumeScale s k) j

/-- The one-character series from (7), including the factor 1/X
    and the exact phase -j log(W)/32. -/
theorem boxSeries {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (x : 0 < X) (χ : DirichletCharacter ℂ q) (hs : s.card ≤ 10)
    (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :
    HasSum (modeCoeff χ hw X s k f c)
      (weightedSum ⌊3*X⌋₊ (twistTest χ w X) (boxArith s k f c) / (X:ℂ)) := by
  let N := max ⌊3*X⌋₊ ⌈boxCap s k⌉₊
  have big : boxCap s k ≤ N :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [← weighted_extend (v.twist x χ) _ (le_max_left _ _ : ⌊3*X⌋₊ ≤ N),weightedSum_apply]
  have m := hasSum_sum (s:=Icc 1 N)
    (f:=fun n j => (boxArith s k f c n:ℂ) * phase q n (Additive.ofMul χ,j) *
      e (-(j:ℝ)*log (volumeScale s k)/32) * boxKernel hw X (volumeScale s k) j)
    (a:=fun n => (boxArith s k f c n:ℂ) * twistTest χ w X n)
    (fun n hn => box_series_term hw X hs χ (mem_Icc.mp hn).1 k f c)
  refine (m.div_const (X:ℂ)).congr_fun fun j => ?_
  rw [modeCoeff,boxCoeff,← box_transform (N:=N) _ big,
    sampleTransform,weightedSum_apply,← sum_mul,← sum_mul]
  unfold volumeScale
  ring

def kernelColumn (χ : DirichletCharacter ℂ q) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (X η : ℝ) (c : Cutoff) (r : ℕ) (j : ℤ) :=
  ∑ u ∈ activeSet (slots r) (depth X) X η,
    modeCoeff χ hw X (slots r) (extendIndex u) (ingredients (muCut X) r) c j

theorem columnSeries {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (x : 0 < X) (χ : DirichletCharacter ℂ q) (c : Cutoff) (hr : r < 5) :
    HasSum (kernelColumn χ hw X η c r) (boxColumn X η (twistTest χ w X) c r / (X:ℂ)) := by
  rw [boxColumn,sum_div]
  apply hasSum_sum
  exact fun _ _ => boxSeries hw v x χ (slots_small hr) _ _ c

def combinedMode (χ : DirichletCharacter ℂ q) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (X η : ℝ) (c : Cutoff) (j : ℤ) :=
  let D := kernelColumn χ hw X η c
  5*D 0 j - 10*D 1 j + 10*D 2 j - 5*D 3 j + D 4 j

theorem mangoldtSeries {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (x : 0 < X) (χ : DirichletCharacter ℂ q) (c : Cutoff) :
    HasSum (combinedMode χ hw X η c)
      ((∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ)*twistTest χ w X n) / (X:ℂ)) := by
  have a := columnSeries hw v x χ c (by decide : 0 < 5)
  have b := columnSeries hw v x χ c (by decide : 1 < 5)
  have d := columnSeries hw v x χ c (by decide : 2 < 5)
  have g := columnSeries hw v x χ c (by decide : 3 < 5)
  have h := columnSeries hw v x χ c (by decide : 4 < 5)
  rw [mangoldtBoxes x (v.twist x χ) c]
  simp only [add_div,sub_div,mul_div_assoc]
  exact ((((a.mul_left 5).sub (b.mul_left 10)).add (d.mul_left 10)).sub (g.mul_left 5)).add h

end

section
open MeasureTheory

/-! ### HeightWindow -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B A h δ : ℝ} {n L U r : ℕ}

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {v : ℕ → ℝ}

def windowHeight (X F B : ℝ) := ⌈F * (log X)^B⌉₊

structure HeightWindow (q J : ℕ) (X A h : ℝ) : Prop where
  j1 : 1 ≤ J
  height : (q:ℝ)*J ≤ X^(1/2:ℝ)*A
  pos : 0 < h
  lo : h ≤ (q:ℝ)*J
  hi : (q:ℝ)*J ≤ h*A

theorem window_eventually (bp : 0 ≤ B) (dp : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (F : ℝ), 1 ≤ F →
      (q:ℝ)*F ≤ X^(1/2:ℝ) →
      HeightWindow q (windowHeight X F B) X (X^δ) (q*F) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop B dp).bound (show (0:ℝ)<1/2 by norm_num)]
    with X xp lp cost
  intro q inst F fp big
  have p : 0 < X := by linarith
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have l : 1 ≤ (log X)^B := one_le_rpow lp bp
  simp only [Real.norm_eq_abs,abs_of_pos (by linarith : 0 < log X ^ B),
    abs_of_pos (rpow_pos_of_pos p _)] at cost
  have f : 0 < F := by linarith
  have fj : F ≤ (windowHeight X F B:ℝ) :=
    (le_mul_of_one_le_right f.le l).trans (Nat.le_ceil _)
  have uj : (windowHeight X F B:ℝ) ≤ F*X^δ := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ F*log X^B)).le.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left cost f.le]
  have hj := (mul_le_mul_of_nonneg_left uj qp.le).trans_eq (mul_assoc _ _ _).symm
  exact ⟨by exact_mod_cast fp.trans fj, hj.trans (mul_le_mul_of_nonneg_right big (by positivity)),
    by positivity, mul_le_mul_of_nonneg_left fj qp.le,hj⟩

def primitiveWindow (q J : ℕ) [NeZero q] : Finset (Sample q) :=
  (univ ×ˢ Icc (-(J:ℤ)) (J:ℤ)).filter fun z => (ch z).IsPrimitive

def significant (q J : ℕ) [NeZero q] (s : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) (X : ℝ) :=
  (primitiveWindow q J).filter fun z => 1/X^2 ≤ ‖boxCoeff s k f c X z‖

lemma significant_iff {z : Sample q} :
    z ∈ significant q J s k f c X ↔
      (-(J:ℤ) ≤ z.2 ∧ z.2 ≤ J) ∧ (ch z).IsPrimitive ∧ 1/X^2 ≤ ‖boxCoeff s k f c X z‖ := by
  simp only [significant,primitiveWindow,mem_filter,mem_product,mem_univ,true_and,
    mem_Icc,and_assoc]

omit [NeZero q] in
lemma coeff_norm (xp : 0 < X) (z : Sample q) (s : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :
    ‖boxCoeff s k f c X z‖ = (∏ i ∈ s, ‖(packets c f k i).eval z‖)/X := by
  rw [boxCoeff,norm_div,norm_mul,norm_e,one_mul,Complex.norm_real,
    Real.norm_of_nonneg xp.le,norm_prod]

lemma significant_product (xp : 0 < X) {z : Sample q} (hz : z ∈ significant q J s k f c X) :
    1 ≤ (∏ i ∈ s, ‖(packets c f k i).eval z‖)*X := by
  have b := (significant_iff.mp hz).2.2
  rw [coeff_norm xp,div_le_div_iff₀ (by positivity) xp] at b
  exact le_of_mul_le_mul_right (by convert b using 1; ring) xp

lemma significant_pos (xp : 0 < X) {z : Sample q} (hz : z ∈ significant q J s k f c X)
    {i : ℕ} (hi : i ∈ s) : 0 < ‖(packets c f k i).eval z‖ := by
  have p := significant_product xp hz
  have z₁ := left_ne_zero_of_mul (zero_lt_one.trans_le p).ne'
  exact lt_of_le_of_ne (norm_nonneg _) ((prod_ne_zero_iff.mp z₁) i hi).symm

/-- Nonemptiness and the coefficient cutoff supply positive lower bounds;
    no layer, factor moments, or auxiliary thresholds are inputs. -/
theorem initialLayer (a : Allowance X A) (hw : HeightWindow q J X A h)
    (act : Active s k X η) (hs : s.card ≤ 10) (kind : ∀ i ∈ s, InputKind (muCut X) (f i))
    (c : Cutoff) (ne : (significant q J s k f c X).Nonempty) :
    ∃ v : ℕ → ℝ, PrimeLayer s v k f c (significant q J s k f c X) J X A h := by
  have xp : 0 < X := by linarith [a.scale]
  let W := significant q J s k f c X
  choose y mem low using (fun i => W.exists_min_image
    (fun z => ‖(packets c f k i).eval z‖) ne)
  refine ⟨fun i => ‖(packets c f k i).eval (y i)‖,hs,kind,ne,hw.j1,
    fun _ hz => (significant_iff.mp hz).1,
    fun i hi => significant_pos xp (mem i) hi,fun i _ z hz => low i z hz,?_,
    hw.height,hw.pos,hw.lo,hw.hi⟩
  exact act.2.trans (mul_le_mul_of_nonneg_right (by linarith [a.big]) xp.le)

omit [NeZero q] in
theorem active_scales (a : Allowance X A) (hw : HeightWindow q J X A h)
    (act : Active s k X η) : (q:ℝ)*J ≤ X^2 ∧ ∀ i ∈ s, lengths k i ≤ X^2 := by
  have p := a.scale
  have ax : A ≤ X := by linarith [a.big,a.budget]
  have half : X^(1/2:ℝ) ≤ X := by
    simpa using rpow_le_rpow_of_exponent_le p.le (show (1/2:ℝ) ≤ 1 by norm_num)
  have prod := act.2.trans (mul_le_mul_of_nonneg_right
    (by linarith [a.big] : (3072:ℝ) ≤ A) (by linarith))
  exact ⟨hw.height.trans ((mul_le_mul half ax (by linarith [a.big]) (by linarith)).trans_eq
    (sq X).symm),fun _ hi => box_lengths a.logsOnly ax prod hi⟩

end

section
open MeasureTheory

/-! ### LevelIndex -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B A h δ : ℝ} {n L U r : ℕ}

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {v : ℕ → ℝ}

omit [NeZero q] in
lemma PrimeLayer.factor_cap (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    (z : Sample q) {i : ℕ} (hi : i ∈ s) :
    ‖(packets c f k i).eval z‖ ≤ X^13 := by
  have ax : A ≤ X := by linarith [a.budget,a.big]
  have u : 2 ≤ X := by linarith [a.big]
  have t := r.packet_trivial a.logsOnly ax r.prod hi z
  have size := box_lengths a.logsOnly ax r.prod hi
  have ap : 0 < A := by linarith [a.big]
  refine t.trans ?_
  calc
    _ ≤ X*X^10*X^2 := by unfold lengths at *; gcongr
    _ = _ := by ring

lemma scaled_factor_range (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    {z : Sample q} (hz : z ∈ significant q J s k f c X) {i : ℕ} (hi : i ∈ s) :
    1 ≤ X^131*‖(packets c f k i).eval z‖ ∧
    X^131*‖(packets c f k i).eval z‖ ≤ X^144 := by
  have x := a.scale
  have xp : 0 < X := by linarith
  constructor
  · have upper : (∏ j ∈ s.erase i, ‖(packets c f k j).eval z‖) ≤ (X^13)^10 := by
      have m : (s.erase i).card ≤ 10 := (card_le_card (erase_subset _ _)).trans r.small
      have t : (∏ j ∈ s.erase i, ‖(packets c f k j).eval z‖) ≤ ∏ _j ∈ s.erase i, X^13 :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ hj =>
          r.factor_cap a z (mem_of_mem_erase hj))
      rw [prod_const] at t
      exact t.trans (pow_le_pow_right₀ (one_le_pow₀ x.le) m)
    have p := significant_product xp hz
    rw [← prod_erase_mul _ _ hi] at p
    refine p.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right upper (norm_nonneg _)) xp.le).trans_eq ?_)
    ring
  · exact (mul_le_mul_of_nonneg_left (r.factor_cap a z hi) (by positivity)).trans_eq (by ring)

def lastLevel (X : ℝ) := Nat.log 2 ⌊X^144⌋₊
def levelOf (X d : ℝ) := Nat.log 2 ⌊X^131*d⌋₊
def levelBase (X : ℝ) (j : ℕ) := 2^j / X^131

set_option maxRecDepth 4000 in
lemma levelOf_range (xp : 0 < X) {d : ℝ} (u : 1 ≤ X^131*d) (v : X^131*d ≤ X^144) :
    levelOf X d ≤ lastLevel X ∧
    levelBase X (levelOf X d) ≤ d ∧ d < 2*levelBase X (levelOf X d) := by
  have n : ⌊X^131*d⌋₊ ≠ 0 := Nat.ne_of_gt ((Nat.one_le_floor_iff _).mpr u)
  have l : (2:ℝ)^levelOf X d ≤ X^131*d := by
    refine le_trans ?_ (Nat.floor_le (by linarith : 0 ≤ X^131*d))
    exact_mod_cast Nat.pow_log_le_self 2 n
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊X^131*d⌋₊
  rw [Nat.floor_lt (by linarith : 0 ≤ X^131*d)] at h
  push_cast at h
  rw [pow_succ' (2:ℝ) (Nat.log 2 ⌊X^131*d⌋₊)] at h
  refine ⟨Nat.log_mono_right (Nat.floor_mono v),?_,?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact l)
  · rw [levelBase,← mul_div_assoc,lt_div_iff₀ (by positivity),mul_comm d]
    unfold levelOf
    exact h

lemma lastLevel_bound (x : 1 < X) :
    (lastLevel X:ℝ)+1 ≤ 300*(1+log X) := by
  have p : 0 < X := by linarith
  have n : ⌊X^144⌋₊ ≠ 0 := Nat.ne_of_gt ((Nat.one_le_floor_iff _).mpr (one_le_pow₀ x.le))
  have h : (2:ℝ)^lastLevel X ≤ X^144 := by
    refine le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ X^144))
    exact_mod_cast Nat.pow_log_le_self 2 n
  have t := log_le_log (by positivity) h
  rw [log_pow,log_pow] at t
  push_cast at t
  have g : 0 ≤ (lastLevel X:ℝ) := by positivity
  nlinarith [log_two_gt_d9,log_pos x]

end

section
open MeasureTheory

/-! ### SampleLayers -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B A h δ : ℝ} {n L U r : ℕ}

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {v : ℕ → ℝ}

def keyOf (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X : ℝ) (z : Sample q) : Indices s :=
  fun i _ => levelOf X ‖(packets c f k i).eval z‖

def threshold {s : Finset ℕ} (X : ℝ) (u : Indices s) (i : ℕ) :=
  levelBase X (extendIndex u i)

def goodWindow (q J : ℕ) [NeZero q] (s : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g) (X : ℝ) :=
  retained s k f hc (significant q J s k f c X)

def sampleLayer (q J : ℕ) [NeZero q] (s : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g) (X : ℝ) (u : Indices s) :=
  (goodWindow q J s k f hc X).filter fun z => keyOf s k f c X z = u

lemma layer_count (hs : s.card ≤ 10) (x : 1 < X) :
    ((indexSet s (lastLevel X)).card:ℝ) ≤ (300*(1+log X))^10 := by
  rw [indexSet_card]
  push_cast
  exact (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ lastLevel X + 1) hs).trans
    (pow_le_pow_left₀ (by positivity) (lastLevel_bound x) _)

variable {hc : ContDiff ℝ ∞ c.g}

lemma key_valid (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    {z : Sample q} (hz : z ∈ goodWindow q J s k f hc X) :
    keyOf s k f c X z ∈ indexSet s (lastLevel X) := by
  refine mem_pi.mpr fun i hi => mem_range.mpr (Nat.lt_succ_of_le ?_)
  obtain ⟨p,t⟩ := scaled_factor_range r a (mem_filter.mp hz).1 hi
  exact (levelOf_range (by linarith [a.scale]) p t).1

lemma sample_range (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    {u : Indices s} {z : Sample q} (hz : z ∈ sampleLayer q J s k f hc X u)
    {i : ℕ} (hi : i ∈ s) :
    threshold X u i ≤ ‖(packets c f k i).eval z‖ ∧
      ‖(packets c f k i).eval z‖ < 2*threshold X u i := by
  obtain ⟨m,e⟩ := mem_filter.mp hz
  obtain ⟨p,t⟩ := scaled_factor_range r a (mem_filter.mp m).1 hi
  rw [← e,threshold,extendIndex,dite_eq_left hi]
  exact (levelOf_range (by linarith [a.scale]) p t).2

theorem makeLayer (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    {u : Indices s} (ne : (sampleLayer q J s k f hc X u).Nonempty) :
    PrimeLayer s (threshold X u) k f c (sampleLayer q J s k f hc X u) J X A h := by
  have xp : 0 < X := by linarith [a.scale]
  refine ⟨r.small,r.kind,ne,r.j1,?_,?_,?_,r.prod,r.height,r.pos,r.bandLo,r.bandHi⟩
  · intro z hz
    exact (significant_iff.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
  · intro i _
    unfold threshold levelBase
    positivity
  · exact fun _ hi _ hz => (sample_range r a hz hi).1

end

section
open MeasureTheory

/-! ### BoxOutcome -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B A h δ : ℝ} {n L U r : ℕ}

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {v : ℕ → ℝ}

variable {hc : ContDiff ℝ ∞ c.g} {K θ ν σ : ℝ}

structure BoxOutcome (q J : ℕ) [NeZero q] (s : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g)
    (X h δ θ ν σ K : ℝ) : Prop where
  scale : (q:ℝ)*J ≤ X^2 ∧ ∀ i ∈ s, lengths k i ≤ X^2
  count : ((indexSet s (lastLevel X)).card:ℝ) ≤ (300*(1+log X))^10
  cover : ∀ z ∈ goodWindow q J s k f hc X, keyOf s k f c X z ∈ indexSet s (lastLevel X)
  exceptional : (∑ z ∈ exceptions s k f hc (significant q J s k f c X),
      ‖boxCoeff s k f c X z‖^(31/16:ℝ)) ≤ boxCost (logScale K X)^(31/16:ℝ) * heightCost
  special : ∀ z ∈ exceptions s k f hc (significant q J s k f c X),
    q=1 ∧ ‖boxCoeff s k f c X z‖ ≤ boxCost (logScale K X) / heightWeight z.2
  layers : ∀ u : Indices s, (sampleLayer q J s k f hc X u).Nonempty →
    PrimeLayer s (threshold X u) k f c (sampleLayer q J s k f hc X u) J X (X^δ) h ∧
    (∀ z ∈ sampleLayer q J s k f hc X u, ∀ i ∈ s,
      ‖(packets c f k i).eval z‖ < 2*threshold X u i) ∧
    layerSaving s (threshold X u) (lengths k) (sampleLayer q J s k f hc X u) X h θ ν σ

theorem BoxOutcome.sum_split (r : BoxOutcome q J s k f hc X h δ θ ν σ K)
    {D : Type*} [AddCommMonoid D] (g : Sample q → D) :
    (∑ z ∈ significant q J s k f c X, g z) =
      ∑ z ∈ exceptions s k f hc (significant q J s k f c X), g z +
      ∑ u ∈ indexSet s (lastLevel X), ∑ z ∈ sampleLayer q J s k f hc X u, g z := by
  rw [show (∑ u ∈ indexSet s (lastLevel X), ∑ z ∈ sampleLayer q J s k f hc X u, g z) =
    ∑ z ∈ goodWindow q J s k f hc X, g z from sum_fiberwise_of_maps_to r.cover g]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

set_option maxRecDepth 4000 in
theorem box_outcome (hw : HeightWindow q J X (X^δ) h)
    (a : Allowance X (X^δ)) (p : processedLayers ℕ hc X δ θ ν σ)
    (la : LogBudget X (logScale K X)) (ax : logScale K X ≤ X)
    (b : WeightBudget c X (logScale K X)) (act : Active s k X η) (hs : s.card ≤ 10)
    (kind : ∀ i ∈ s, InputKind (muCut X) (f i)) :
    BoxOutcome q J s k f hc X h δ θ ν σ K := by
  let S := significant q J s k f c X
  have prim : ∀ z ∈ S, (ch z).IsPrimitive := fun _ hz => (significant_iff.mp hz).2.1
  have prod : volumeScale s k ≤ logScale K X*X :=
    act.2.trans (mul_le_mul_of_nonneg_right (by linarith [la.big]) (by linarith [la.scale]))
  have start := initialLayer a hw act hs kind c
  refine ⟨active_scales a hw act,layer_count hs a.scale,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨v,r⟩ := start ⟨z,(mem_filter.mp hz).1⟩
    exact key_valid r a hz
  · rcases S.eq_empty_or_nonempty with e | ne
    · have kp : 0 ≤ boxCost (logScale K X) := by
        have hp : 0 < logScale K X := by linarith [la.big]
        unfold boxCost
        positivity
      rw [show significant q J s k f c X = ∅ from e,exceptions,filter_empty,sum_empty]
      have := heightCost_one
      positivity
    obtain ⟨v,r⟩ := start ne
    exact r.exception_moment hc la ax prod b prim
  · intro z hz
    obtain ⟨m,t⟩ := mem_filter.mp hz
    obtain ⟨v,r⟩ := start ⟨z,m⟩
    exact r.exceptional la ax prod b m (prim z m) t
  intro u ne
  obtain ⟨z,hz⟩ := ne
  have m := (mem_filter.mp (mem_filter.mp hz).1).1
  obtain ⟨v,r⟩ := start ⟨z,m⟩
  have t := makeLayer r a (show (sampleLayer q J s k f hc X u).Nonempty from ⟨z,hz⟩)
  have ok : ∀ y ∈ sampleLayer q J s k f hc X u, (ch y).IsPrimitive :=
    fun y hy => prim y (mem_filter.mp (mem_filter.mp hy).1).1
  refine ⟨t,fun _ hy _ hi => (sample_range (hc:=hc) (u:=u) r a hy hi).2,?_⟩
  refine (p t ok).2.2 _ ?_ t.ne
  intro y hy
  exact mem_filter.mpr ⟨hy,(mem_filter.mp (mem_filter.mp hy).1).2⟩

end

section
open MeasureTheory

/-! ### ActualLayers -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B A h δ : ℝ} {n L U r : ℕ}

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {v : ℕ → ℝ}

/-- The conductor and F determine h and J. No candidate sample sets,
    auxiliary thresholds, height estimates or layer data are supplied. -/
def ActualLayers (B X δ θ ν σ K : ℝ) : Prop :=
  ∀ {q : ℕ} [NeZero q] {F : ℝ}, 1 ≤ F → (q:ℝ)*F ≤ X^(1/2:ℝ) →
    ∀ (η : ℝ) {r : ℕ}, r < 5 →
    ((activeSet (slots r) (depth X) X η).card:ℝ) ≤ (8*(1+log X))^10 ∧
    ∀ u ∈ activeSet (slots r) (depth X) X η,
      BoxOutcome q (windowHeight X F B) (slots r) (extendIndex u)
        (ingredients (muCut X) r) standardCutoff_smooth X (q*F) δ θ ν σ K

theorem actualLayers_of_processed {θ ν σ : ℝ} (bp : 0 ≤ B) (dp : 0 < δ)
    (du : δ ≤ 1/2) (p : ∀ᶠ X in atTop, processedLayers ℕ standardCutoff_smooth X δ θ ν σ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X in atTop, ActualLayers B X δ θ ν σ K := by
  obtain ⟨K,kp,t⟩ := cutoffLogBudget standardCutoff_smooth
  refine ⟨K,kp,?_⟩
  filter_upwards [eventuallyAllowance dp du,window_eventually bp dp,
    logScale_le_eventually kp,p] with X a hw ax v
  intro q inst F fp big η r hr
  obtain ⟨la,b⟩ := t X a.scale
  refine ⟨active_count_log (slots_small hr) a.scale η,?_⟩
  intro u hu
  exact box_outcome (hw q F fp big) a v la ax b (mem_filter.mp hu).2 (slots_small hr)
    (fun i _ => ingredients_kind _ _ i)

theorem improvedActual (bp : 0 ≤ B) {θ : ℝ} (t : θ < 1/2) :
    ∃ ν δ σ K : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ 0 < δ ∧ 0 < σ ∧
      σ = min (3/64) (1-2*ν)/2 ∧ 1 ≤ K ∧
      ∀ᶠ X in atTop, ActualLayers B X δ θ ν σ K := by
  obtain ⟨ν,δ,σ,u,n,dp,sp,e,ds,ev⟩ := improvedEventually ℕ t
  have pv : ∀ᶠ X in atTop, processedLayers ℕ standardCutoff_smooth X δ θ ν σ := by
    filter_upwards [eventuallyAllowance dp ds,
      eventuallyWeightBudget standardCutoff_smooth dp,ev] with X a b l
    exact processLayers standardCutoff_smooth a b (poissonTransfer a l)
  obtain ⟨K,kp,v⟩ := actualLayers_of_processed bp dp ds pv
  exact ⟨ν,δ,σ,K,u,n,dp,sp,e,kp,v⟩

def oscillatingTest (w : ℝ → ℂ) (ξ t : ℝ) := w t * e (ξ*t)

lemma oscillatingTest_smooth {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (ξ : ℝ) :
    ContDiff ℝ ∞ (oscillatingTest w ξ) := by
  unfold oscillatingTest e
  have l : ContDiff ℝ ∞ (fun t : ℝ => (↑(ξ*t):ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      complex_lift (contDiffAt_const.mul contDiffAt_id)
  exact hw.mul (((contDiff_const.mul l).mul contDiff_const).cexp)

omit [NeZero q] in
theorem oscillatingSeries {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (x : 0 < X) (χ : DirichletCharacter ℂ q) (ξ : ℝ) :
    HasSum (combinedMode χ (oscillatingTest_smooth hw ξ) X η standardCutoff)
      ((∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ)*
        (χ n * (w (n/X) * e (ξ*(n/X))))) / (X:ℂ)) :=
  mangoldtSeries (oscillatingTest_smooth hw ξ)
    (fun t h => v t (left_ne_zero_of_mul h)) x χ standardCutoff

end

end GoldbachReview
end
