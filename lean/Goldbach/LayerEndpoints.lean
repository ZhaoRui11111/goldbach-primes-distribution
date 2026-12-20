import RawLayer


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

open Filter

variable {ι : Type*} {q J : ℕ} [NeZero q] {s : Finset ι} {p : ι → Poly}
  {m v : ι → ℝ} {C X A h θ ν : ℝ} {W : Finset (Sample q)}

def layerSaving (s : Finset ι) (v m : ι → ℝ) (W : Finset (Sample q))
    (X h θ ν σ : ℝ) :=
  saving s (fun i => v i^2/m i) (radius W) h (X^2/(∏ i ∈ s, v i)^2) X θ ν σ

theorem Raw.base (b : Raw s v m p W J C X A h) (long : LongBound s m p W J X A)
    (loss : 12*log (A^100) ≤ log X/700) :
    layerSaving s v m W X h (3/7) (43/100) (9/3200) := by
  obtain ⟨bx⟩ := b.box long
  refine bx.base ?_ loss
  intro ht
  exact b.fourthAt long (by norm_num)
    (b.bandHi.trans (mul_le_mul_of_nonneg_right ht.le (by linarith [b.budget.one])))

theorem Raw.improved (b : Raw s v m p W J C X A h) (long : LongBound s m p W J X A)
    (t : θ < ν) (n : ν < 1/2)
    (margin : 12*log (A^100) ≤ (ν-θ)*log X)
    (gap : 20*log (A^100) ≤ (1-2*ν)*log X) (loss : 4*log (A^100) ≤ 3*log X/64) :
    layerSaving s v m W X h θ ν (min (3/64) (1-2*ν)/2) := by
  obtain ⟨bx⟩ := b.box long
  have a := b.budget.one
  refine (bx.improved t n ?_ ?_ margin gap loss).2.2
  · intro ht
    exact b.fourthAt long le_rfl
      (b.bandHi.trans (mul_le_mul_of_nonneg_right ht.le (by linarith)))
  · intro ht
    have hp := b.pos.trans_le b.bandLo
    exact b.fourth long hp (le_mul_of_one_le_left hp.le a) (ht.trans b.bandLo)

/-- Uniformity in the dyadic box, modulus and sample set at a given X. -/
def allLayers (ι : Type*) (X δ θ ν σ : ℝ) : Prop :=
  ∀ {q J : ℕ} [NeZero q] {s : Finset ι} {p : ι → Poly} {m v : ι → ℝ}
    {C h : ℝ} {W : Finset (Sample q)},
    LayerInput s v m p W J C X (X^δ) h →
    LongBound s m p W J X (X^δ) → layerSaving s v m W X h θ ν σ

/-- A fixed power budget is enough for the base case. -/
theorem baseEventually (ι : Type*) :
    ∀ᶠ X : ℝ in atTop, allLayers ι X (1/1000000) (3/7) (43/100) (9/3200) := by
  filter_upwards [eventuallyAllowance (δ := 1/1000000) (by norm_num) (by norm_num)] with X b
  intro q J inst s p m v C h W input long
  have r : Raw s v m p W J C X (X^(1/1000000:ℝ)) h := ⟨input,b⟩
  apply r.base long
  rw [log_pow,log_rpow (by linarith [b.scale])]
  push_cast
  linarith [log_pos b.scale]

/-- The exponent budget can depend on the fixed level θ, but never on
    the modulus, the layer or the factorisation. -/
theorem improvedEventually (ι : Type*) (ht : θ < 1/2) :
    ∃ ν δ σ : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ 0 < δ ∧ 0 < σ ∧
      σ = min (3/64) (1-2*ν)/2 ∧ δ ≤ 1/2 ∧
      ∀ᶠ X : ℝ in atTop, allLayers ι X δ θ ν σ := by
  obtain ⟨ν,σ,t,n,e,sp⟩ := chooseLevel ht
  have v := (le_max_left θ (2/5)).trans_lt t
  let δ := min (1/1000000) (min ((ν-θ)/1200) ((1-2*ν)/2000))
  have dp : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have d₁ : δ ≤ 1/1000000 := min_le_left ..
  have d₂ : δ ≤ (ν-θ)/1200 := (min_le_right ..).trans (min_le_left ..)
  have d₃ : δ ≤ (1-2*ν)/2000 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨ν,δ,σ,t,n,dp,sp,e,by linarith,?_⟩
  filter_upwards [eventuallyAllowance dp (by linarith)] with X b
  intro q J inst s p m w C h W input long
  have r : Raw s w m p W J C X (X^δ) h := ⟨input,b⟩
  rw [e]
  have xp := log_pos b.scale
  have g : log ((X^δ)^100) = 100*(δ*log X) := by
    rw [log_pow,log_rpow (by linarith [b.scale])]
    push_cast
    rfl
  apply r.improved long v n
  · rw [g]; linarith [mul_le_mul_of_nonneg_right d₂ xp.le]
  · rw [g]; linarith [mul_le_mul_of_nonneg_right d₃ xp.le]
  · rw [g]; linarith [mul_le_mul_of_nonneg_right d₁ xp.le]

end
end GoldbachReview
