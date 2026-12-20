import PrimeFactors


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

open Filter
open scoped ArithmeticFunction.zeta

variable {ι : Type*} {q J : ℕ} {W : Finset (Sample q)} {s : Finset ι}
  {v : ι → ℝ} {k : ι → ℕ} {f : ι → ArithmeticFunction ℝ} {c : Cutoff}
  {X h A : ℝ}

def lengths (k : ι → ℕ) (i : ι) : ℝ := 2^(k i)
def packets (c : Cutoff) (f : ι → ArithmeticFunction ℝ) (k : ι → ℕ) (i : ι) :=
  c.packet (f i) (k i)

structure PrimeLayer (s : Finset ι) (v : ι → ℝ) (k : ι → ℕ)
    (f : ι → ArithmeticFunction ℝ) (c : Cutoff) (W : Finset (Sample q))
    (J : ℕ) (X A h : ℝ) : Prop where
  small : s.card ≤ 10
  kind : ∀ i ∈ s, InputKind ⌊(3*X)^(1/5:ℝ)⌋₊ (f i)
  ne : W.Nonempty
  j1 : 1 ≤ J
  heights : Heights W J
  vpos : ∀ i ∈ s, 0 < v i
  large : ∀ i ∈ s, ∀ z ∈ W, v i ≤ ‖(packets c f k i).eval z‖
  prod : (∏ i ∈ s, lengths k i) ≤ A*X
  height : (q:ℝ)*J ≤ X^(1/2:ℝ)*A
  pos : 0 < h
  bandLo : h ≤ (q:ℝ)*J
  bandHi : (q:ℝ)*J ≤ h*A

/-- The remaining analytic input is restricted to smooth, long factors.
    The exceptional samples that violate the first inequality are handled
    separately in the manuscript. -/
def SmoothMoment (s : Finset ι) (k : ι → ℕ) (f : ι → ArithmeticFunction ℝ)
    (c : Cutoff) (W : Finset (Sample q)) (J : ℕ) (X A : ℝ) : Prop :=
  ∀ i ∈ s, (f i = (ζ : ArithmeticFunction ℝ) ∨ f i = ArithmeticFunction.log) →
    A*((q:ℝ)*J+X^(2/5:ℝ)) < (lengths k i)^2 →
    ∃ P₀ : Sample q → ℂ,
      (∀ z ∈ W, 2*‖P₀ z‖ ≤ ‖(packets c f k i).eval z‖) ∧
      (∑ z ∈ W, ‖(packets c f k i).eval z - P₀ z‖^4) ≤
        A^10 * (lengths k i)^2 * ((q:ℝ)*J+X^(2/5:ℝ)) / 16

lemma PrimeLayer.inputLogs (r : PrimeLayer s v k f c W J X A h) (a : LogBudget X A)
    (small : A ≤ X) :
    LayerInput s v (lengths k) (packets c f k) W J (1+2*log X) X A h := by
  have one (i : ι) : 1 ≤ lengths k i := one_le_pow₀ (by norm_num)
  have size : ∀ i ∈ s, (2:ℝ)^(k i) ≤ X^2 := by
    intro i hi
    have t : lengths k i ≤ ∏ j ∈ s, lengths k j := by
      simpa using prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.mpr hi)
        (fun j _ => le_trans zero_le_one (one j)) (fun j _ _ => one j)
    refine (t.trans r.prod).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right small (by linarith [a.scale])
  exact ⟨inputFactors q c a r.small r.kind size, by linarith [a.logs,log_pos a.scale],
    r.ne,r.j1,r.heights,r.vpos,r.large,r.prod,r.height,r.pos,r.bandLo,r.bandHi⟩

lemma PrimeLayer.input (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A) :
    LayerInput s v (lengths k) (packets c f k) W J (1+2*log X) X A h :=
  r.inputLogs a.logsOnly (by linarith [a.big,a.budget])

theorem PrimeLayer.long (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    (analytic : SmoothMoment s k f c W J X A) :
    LongBound s (lengths k) (packets c f k) W J X A := by
  intro i hi gt
  rcases r.kind i hi with mu|smooth
  · obtain ⟨z,hz⟩ := r.ne
    have nz : (packets c f k i).eval z ≠ 0 :=
      norm_pos_iff.mp ((r.vpos i hi).trans_le (r.large i hi z hz))
    unfold packets at nz
    rw [mu] at nz
    exact False.elim ((not_lt_of_ge (mu_is_short (J := J) a.logsOnly nz)) gt)
  · obtain ⟨P,keep,moment⟩ := analytic i hi smooth gt
    exact (removeZeroFrequency keep moment).trans_eq (by ring)

def primeLayers (ι : Type*) (X δ θ ν σ : ℝ) : Prop :=
  ∀ {q J : ℕ} [NeZero q] {s : Finset ι} {k : ι → ℕ} {v : ι → ℝ}
    {f : ι → ArithmeticFunction ℝ} {c : Cutoff} {h : ℝ} {W : Finset (Sample q)},
    PrimeLayer s v k f c W J X (X^δ) h →
    SmoothMoment s k f c W J X (X^δ) → layerSaving s v (lengths k) W X h θ ν σ

theorem primeLayerTransfer {δ θ ν σ : ℝ} (a : Allowance X (X^δ))
    (layers : allLayers ι X δ θ ν σ) : primeLayers ι X δ θ ν σ := by
  intro q J inst s k v f c h W r analytic
  exact layers (r.input a) (r.long a analytic)

theorem basePrimeLayers (ι : Type*) :
    ∀ᶠ X : ℝ in atTop, primeLayers ι X (1/1000000) (3/7) (43/100) (9/3200) := by
  filter_upwards [eventuallyAllowance (δ := 1/1000000) (by norm_num) (by norm_num),
    baseEventually ι] with X b h using primeLayerTransfer b h

theorem improvedPrimeLayers (ι : Type*) {θ : ℝ} (t : θ < 1/2) :
    ∃ ν δ σ : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ 0 < δ ∧ 0 < σ ∧
      σ = min (3/64) (1-2*ν)/2 ∧
      ∀ᶠ X : ℝ in atTop, primeLayers ι X δ θ ν σ := by
  obtain ⟨ν,δ,σ,u,n,dp,sp,e,dsmall,ev⟩ := improvedEventually ι t
  refine ⟨ν,δ,σ,u,n,dp,sp,e,?_⟩
  filter_upwards [eventuallyAllowance dp dsmall, ev] with X b h using primeLayerTransfer b h

end
end GoldbachReview
