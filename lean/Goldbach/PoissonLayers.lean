import LongFourth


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

def scaledAt (hc : ContDiff ℝ ∞ c.g) (k : ℕ) (f : ArithmeticFunction ℝ) (z : Sample q) :=
  scaled q c hc k f z.2

def zeroTerm (hc : ContDiff ℝ ∞ c.g) (k : ℕ) (f : ArithmeticFunction ℝ) (z : Sample q) :=
  mode z (scaledAt hc k f z) 0

/-- Retained layers of smooth factors. The zero term is fixed by the
    actual Poisson formula. It cannot be chosen to fit a moment bound. -/
structure RegularLayer (s : Finset ι) (k : ι → ℕ) (f : ι → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (W : Finset (Sample q)) (J : ℕ) (X A : ℝ) : Prop where
  prim : ∀ z ∈ W, (ch z).IsPrimitive
  kept : q = 1 → ∀ i ∈ s, (f i = (ζ : ArithmeticFunction ℝ) ∨ f i = ArithmeticFunction.log) →
    ∀ z ∈ W, 2*‖zeroTerm hc (k i) (f i) z‖ ≤ ‖(packets c f k i).eval z‖
  bounds : ∀ i ∈ s, (f i = (ζ : ArithmeticFunction ℝ) ∨ f i = ArithmeticFunction.log) →
    A*((q:ℝ)*J+X^(2/5:ℝ)) < (lengths k i)^2 →
    ∃ L : ℝ, 0 ≤ L ∧ L^4 ≤ A ∧ ∀ z ∈ W, ∀ sign : ℤ, sign = 1 ∨ sign = -1 →
      Oscillation (scaledAt hc (k i) (f i) z) z.2 sign q (hScale z.2) (lengths k i) L

theorem RegularLayer.toMoment {hc : ContDiff ℝ ∞ c.g}
    (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    (e : RegularLayer s k f hc W J X A) :
    SmoothMoment s k f c W J X A := by
  have xp : 0 < X := by linarith [a.scale]
  have ap : 1 ≤ A := a.one
  have qb := Nat.pos_of_ne_zero (NeZero.ne q)
  have jq : 1 ≤ q*J := Nat.mul_pos qb r.j1
  have height : (q:ℝ)*J ≤ X^2 := by
    have ht : X^(1/2:ℝ) ≤ X := by
      simpa using rpow_le_rpow_of_exponent_le a.scale.le (show (1/2:ℝ) ≤ 1 by norm_num)
    have t : A ≤ X := by linarith [a.budget]
    exact r.height.trans ((mul_le_mul ht t (by linarith) xp.le).trans_eq (sq X).symm)
  have logs := a.logsOnly.logCost jq (by exact_mod_cast height)
  intro i hi kind long
  obtain ⟨L,lp,loss,osc⟩ := e.bounds i hi kind long
  let F : Sample q → 𝓢(ℝ,ℂ) := scaledAt hc (k i) (f i)
  let M := lengths k i
  have up : (q:ℝ)*J ≤ (q:ℝ)*J+X^(2/5:ℝ) := le_add_of_nonneg_right (by positivity)
  have sy : (q:ℝ)*J ≤ M^2 := by
    exact up.trans ((le_mul_of_one_le_left (by positivity) ap).trans long.le)
  have t : Transform (packets c f k i) F W J M A L :=
    ⟨logs,one_le_pow₀ (by norm_num),r.j1,r.heights,sy,lp,loss,e.prim,
      fun _ _ => scaledGrid hc kind,osc⟩
  refine ⟨zeroTerm hc (k i) (f i), ?_, (longFourth t).trans ?_⟩
  · intro z hz
    by_cases he : q = 1
    · exact e.kept he i hi kind z hz
    · rw [zeroTerm,zero_mode (e.prim z hz) he,norm_zero,mul_zero]
      exact norm_nonneg _
  · have p : 0 < A := by linarith
    calc
      _ ≤ (A/16)*A^9*M^2*((q:ℝ)*J+X^(2/5:ℝ)) := by
        have hu : 4194304 ≤ A/16 := by linarith [a.big]
        gcongr
      _ = _ := by unfold M; ring

def poissonLayers (ι : Type*) (X δ θ ν σ : ℝ) : Prop :=
  ∀ {q J : ℕ} [NeZero q] {s : Finset ι} {k : ι → ℕ} {v : ι → ℝ}
    {f : ι → ArithmeticFunction ℝ} {c : Cutoff} {h : ℝ} {W : Finset (Sample q)}
    (hc : ContDiff ℝ ∞ c.g),
    PrimeLayer s v k f c W J X (X^δ) h → RegularLayer s k f hc W J X (X^δ) →
    layerSaving s v (lengths k) W X h θ ν σ

theorem poissonTransfer {δ θ ν σ : ℝ} (a : Allowance X (X^δ))
    (layers : allLayers ι X δ θ ν σ) : poissonLayers ι X δ θ ν σ := by
  intro q J inst s k v f c h W hc r e
  exact primeLayerTransfer a layers r (e.toMoment r a)

theorem basePoisson (ι : Type*) :
    ∀ᶠ X : ℝ in atTop, poissonLayers ι X (1/1000000) (3/7) (43/100) (9/3200) := by
  filter_upwards [eventuallyAllowance (δ := 1/1000000) (by norm_num) (by norm_num),
    baseEventually ι] with X b t using poissonTransfer b t

theorem improvedPoisson (ι : Type*) {θ : ℝ} (t : θ < 1/2) :
    ∃ ν δ σ : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ 0 < δ ∧ 0 < σ ∧
      σ = min (3/64) (1-2*ν)/2 ∧
      ∀ᶠ X : ℝ in atTop, poissonLayers ι X δ θ ν σ := by
  obtain ⟨ν,δ,σ,u,n,dp,sp,e,ds,ev⟩ := improvedEventually ι t
  refine ⟨ν,δ,σ,u,n,dp,sp,e,?_⟩
  filter_upwards [eventuallyAllowance dp ds,ev] with X b h using poissonTransfer b h

end
end GoldbachReview
