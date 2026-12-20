import WeightBudget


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

variable {q J : ℕ} [NeZero q] {c : Cutoff} {X A : ℝ}


/-- A single main term works simultaneously for every subset of primitive
    samples, before deleting the samples on which it dominates. -/
def SingleFourth (q J k : ℕ) (c : Cutoff) (f : ArithmeticFunction ℝ) (X B : ℝ) : Prop :=
  ∃ P : Sample q → ℂ,
    (f = cutMu ⌊(3*X)^(1/5:ℝ)⌋₊ → P = 0) ∧
    (q ≠ 1 → ∀ z, (ch z).IsPrimitive → P z = 0) ∧
    (∀ z, (ch z).IsPrimitive → ‖P z‖ ≤ 2^k*B/(1+|(z.2:ℝ)|)^2) ∧
    ∀ W : Finset (Sample q), Heights W J → (∀ z ∈ W, (ch z).IsPrimitive) →
      (∑ z ∈ W, ‖(c.packet f k).eval z - P z‖^4) ≤
        B*((2:ℝ)^k)^2*((q:ℝ)*J+X^(2/5:ℝ))

lemma single_short {k : ℕ} {f : ArithmeticFunction ℝ} (a : LogBudget X A)
    (kind : InputKind ⌊(3*X)^(1/5:ℝ)⌋₊ f) (size : (2:ℝ)^k ≤ X^2)
    (hj : 1 ≤ J) (sh : ((2:ℝ)^k)^2 ≤ A*((q:ℝ)*J+X^(2/5:ℝ))) :
    SingleFourth q J k c f X (A^10) := by
  refine ⟨0,fun _ => rfl,fun _ _ _ => rfl,fun z _ => ?_,?_⟩
  · rw [Pi.zero_apply,norm_zero]
    positivity
  intro W hw _
  let S : Finset Unit := {()}
  have a₁ := inputFactors (s:=S) (k:=fun _ => k) (f:=fun _ => f) q c a
    (by simp [S]) (fun _ _ => kind) (fun _ _ => size)
  simp only [Pi.zero_apply,sub_zero]
  exact a₁.short a (by linarith [a.logs,log_pos a.scale]) hj hw
    (show () ∈ S by simp [S]) size sh

lemma cost_bound {R : ℝ} (l : (10982400*(8*R))^4 ≤ A)
    (ap : 1 ≤ A) : 2097152*R ≤ A^10 := by
  have p : 2097152*R ≤ A := by
    by_cases z : 1 ≤ 10982400*(8*R)
    · exact (show 2097152*R ≤ 10982400*(8*R) by linarith).trans
        ((le_self_pow₀ z (by decide : (4:ℕ) ≠ 0)).trans l)
    · linarith
  exact p.trans (le_self_pow₀ ap (by decide : (10:ℕ) ≠ 0))

theorem singleFourth (hc : ContDiff ℝ ∞ c.g) (a : LogBudget X A)
    (b : WeightBudget c X A) (hj : 1 ≤ J) (height : (q:ℝ)*J ≤ X^2)
    (k : ℕ) (f : ArithmeticFunction ℝ) (kind : InputKind ⌊(3*X)^(1/5:ℝ)⌋₊ f)
    (size : (2:ℝ)^k ≤ X^2) : SingleFourth q J k c f X (A^10) := by
  by_cases sh : ((2:ℝ)^k)^2 ≤ A*((q:ℝ)*J+X^(2/5:ℝ))
  · exact single_short a kind size hj sh
  have xp : 0 < X := by linarith [a.scale]
  have ap := a.one
  have p : 0 < A := by linarith
  by_cases mu : f = cutMu ⌊(3*X)^(1/5:ℝ)⌋₊
  · refine ⟨0,fun _ => rfl,fun _ _ _ => rfl,fun z _ => ?_,?_⟩
    · rw [Pi.zero_apply,norm_zero]
      positivity
    intro W _ _
    have vanish (z : Sample q) : (c.packet f k).eval z = 0 := by
      rw [mu]
      exact by_contra fun nz => sh (mu_is_short a nz)
    simp only [vanish,Pi.zero_apply,sub_zero,norm_zero,zero_pow (by decide : 4 ≠ 0),sum_const_zero]
    positivity
  have sm := Or.resolve_left kind mu
  obtain ⟨R,l,⟨w⟩⟩ := b k f sm size
  have rp := w.d₀.pos
  refine ⟨zeroTerm hc k f,fun h => (mu h).elim,fun h z prim => zero_mode prim h,?_,?_⟩
  · intro z prim
    refine (zeroTerm_decay hc w z prim).trans ?_
    have := cost_bound l ap
    gcongr
  intro W hw prim
  have pq := Nat.pos_of_ne_zero (NeZero.ne q)
  have logs := a.logCost (show 1 ≤ q*J from Nat.mul_pos pq hj) (by exact_mod_cast height)
  have long : (q:ℝ)*J ≤ ((2:ℝ)^k)^2 :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ X^(2/5:ℝ))).trans
      ((le_mul_of_one_le_left (by positivity) ap).trans (le_of_not_ge sh))
  have t : Transform (c.packet f k) (scaledAt hc k f) W J (2^k) A (10982400*(8*R)) :=
    ⟨logs,one_le_pow₀ (by norm_num),hj,hw,long,by positivity,l,prim,
      fun _ _ => scaledGrid hc sm,fun z _ s hs => oscillation_of_smooth4 hc w z.2 s hs⟩
  refine (longFourth t).trans ?_
  have u : (q:ℝ)*J ≤ (q:ℝ)*J+X^(2/5:ℝ) := le_add_of_nonneg_right (by positivity)
  have v : 4194304 ≤ A := by linarith [a.big]
  rw [show A^10 = A*A^9 by ring]
  gcongr

omit [NeZero q] in
lemma SingleFourth.mono {k : ℕ} {f : ArithmeticFunction ℝ} {B C : ℝ}
    (v : SingleFourth q J k c f X B) (le : B ≤ C) (xp : 0 ≤ X) :
    SingleFourth q J k c f X C := by
  obtain ⟨P,m,z,t,u⟩ := v
  refine ⟨P,m,z,fun y p => (t y p).trans ?_,fun W h prim => (u W h prim).trans ?_⟩
  · gcongr
  · gcongr

/-- Equation (11) with an arbitrary power loss. The starting scale is
    uniform in the conductor, height, factor, and subset of samples. -/
theorem fourthMoment11 (hc : ContDiff ℝ ∞ c.g) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q J : ℕ} [NeZero q], 1 ≤ J → (q:ℝ)*J ≤ X^2 →
      ∀ (k : ℕ) (f : ArithmeticFunction ℝ), InputKind ⌊(3*X)^(1/5:ℝ)⌋₊ f →
      (2:ℝ)^k ≤ X^2 → SingleFourth q J k c f X (X^ε) := by
  let δ := min (ε/10) (1/2)
  have dp : 0 < δ := lt_min (by positivity) (by norm_num)
  filter_upwards [eventuallyAllowance dp (min_le_right _ _),eventuallyWeightBudget hc dp]
    with X a b
  intro q J inst hj height k f kind size
  have xp := a.scale
  refine (singleFourth hc a.logsOnly b hj height k f kind size).mono ?_ (by linarith)
  rw [← rpow_mul_natCast (show 0 ≤ X by linarith)]
  apply rpow_le_rpow_of_exponent_le xp.le
  norm_num
  linarith [show δ ≤ ε/10 from min_le_left _ _]

def logScale (K X : ℝ) := (K*(1+log X))^4

/-- The single-factor argument never needs the pointwise divisor bound.
    Its entire budget can be chosen as a fourth power of a logarithm. -/
theorem cutoffLogBudget (hc : ContDiff ℝ ∞ c.g) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ X : ℝ, 1 < X →
      LogBudget X (logScale K X) ∧ WeightBudget c X (logScale K X) := by
  obtain ⟨D,p,b⟩ := uniformWeights hc
  let K := 2^30 + 175718400*D
  have ku : 2^30 ≤ K := by unfold K; linarith
  have kp : 1 ≤ K := by linarith
  refine ⟨K,kp,?_⟩
  intro X x
  have lp := log_pos x
  have lo : K ≤ K*(1+log X) := by nlinarith
  have hi : K*(1+log X) ≤ logScale K X :=
    le_self_pow₀ (kp.trans lo) (by decide : (4:ℕ) ≠ 0)
  refine ⟨⟨x,ku.trans (lo.trans hi),le_trans ?_ hi⟩,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  intro k f kind size
  obtain ⟨R,up,⟨w⟩⟩ := b k f kind
  refine ⟨R,?_,⟨w⟩⟩
  have h := log_le_log (by positivity) size
  rw [log_pow X,Nat.cast_ofNat] at h
  have r := w.d₀.pos
  unfold logScale K
  apply pow_le_pow_left₀ (by positivity)
  linarith [mul_le_mul_of_nonneg_left (show 1+log (2^k:ℝ) ≤ 2*(1+log X) by linarith)
    (show 0 ≤ D by linarith)]

/-- Equation (11) in the manuscript's fixed-logarithmic-loss convention.
    The exponent 40 and the constant are uniform in all box parameters. -/
theorem fourthMoment11_log (hc : ContDiff ℝ ∞ c.g) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 < X → ∀ {q J : ℕ} [NeZero q],
      1 ≤ J → (q:ℝ)*J ≤ X^2 → ∀ (k : ℕ) (f : ArithmeticFunction ℝ),
      InputKind ⌊(3*X)^(1/5:ℝ)⌋₊ f → (2:ℝ)^k ≤ X^2 →
      SingleFourth q J k c f X (C*(1+log X)^40) := by
  obtain ⟨K,kp,t⟩ := cutoffLogBudget hc
  refine ⟨K^40,by positivity,?_⟩
  intro X x q J inst hj height k f kind size
  obtain ⟨a,b⟩ := t X x
  rw [← mul_pow,show (40:ℕ) = 4*10 by decide,pow_mul]
  exact singleFourth hc a b hj height k f kind size

end
end GoldbachReview
