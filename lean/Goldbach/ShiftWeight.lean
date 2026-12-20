import CircleGoals

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open MeasureTheory

open Filter


variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}

def shifts (X θ : ℝ) : Finset (ℕ × ℕ) :=
  ((moduli X θ) ×ˢ range ⌊X^θ⌋₊).filter fun p => p.2 < p.1 ∧ p.2.Coprime p.1

lemma shifts_mem : p ∈ shifts X θ ↔ p.1 ∈ moduli X θ ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  simp only [shifts,mem_filter,mem_product,mem_range]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1.trans_le (mem_Icc.mp h.1).2⟩,h.2⟩⟩

lemma shifts_sum (X θ : ℝ) (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ shifts X θ, f p = ∑ d ∈ moduli X θ, ∑ a ∈ range d with a.Coprime d, f (d,a) := by
  rw [shifts,sum_filter,sum_product]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨h.1.trans_le (mem_Icc.mp hd).2,h⟩⟩

def turn (t s : ℝ) (p : ℕ × ℕ) := s * ((p.2:ℝ)/p.1 + t)

def shiftGate (X T t s : ℝ) (p : ℕ × ℕ) :=
  {x : ℝ | (if s = 1 then x else x + turn t s p) ∈ minorSet X T p.1}

def shiftTerm (X T t s : ℝ) (p : ℕ × ℕ) (x : ℝ) :=
  if x ∈ shiftGate X T t s p then (tau p.1)⁻¹ * primeSquare X (x + turn t s p) else 0

def shiftWeight (X θ T t s x : ℝ) := X * ∑ p ∈ shifts X θ, shiftTerm X T t s p x

lemma shiftGate_meas (X T t s : ℝ) (p : ℕ × ℕ) :
    MeasurableSet (shiftGate X T t s p) :=
  (minor_measurable p.1 T (T/X)).preimage
    (show Measurable (fun x : ℝ => if s = 1 then x else x + turn t s p) by
      by_cases h : s = 1 <;> simp only [h,↓reduceIte] <;> fun_prop)

lemma primeSquare_cont (X : ℝ) : Continuous (primeSquare X) := by
  unfold primeSquare
  simp_rw [primeWave_eq]
  unfold e
  fun_prop

lemma primeSquare_period (X : ℝ) : Function.Periodic (primeSquare X) 1 := by
  intro x
  unfold primeSquare
  rw [show primeWave X (x+1) = primeWave X x by simpa using primeWave_shift X x 1]

lemma shiftTerm_meas (X T t s : ℝ) (p : ℕ × ℕ) :
    Measurable (shiftTerm X T t s p) :=
  Measurable.ite (shiftGate_meas X T t s p)
    (measurable_const.mul ((primeSquare_cont X).measurable.comp
      (measurable_id.add_const _))) measurable_const

lemma shiftWeight_meas (X θ T t s : ℝ) : Measurable (shiftWeight X θ T t s) :=
  measurable_const.mul (measurable_fun_sum _ fun p _ => shiftTerm_meas X T t s p)

lemma shiftTerm_nn (X T t s : ℝ) (p : ℕ × ℕ) (x : ℝ) : 0 ≤ shiftTerm X T t s p x := by
  unfold shiftTerm primeSquare tau
  split <;> positivity

lemma shiftWeight_nn (xp : 0 ≤ X) (θ T t s x : ℝ) : 0 ≤ shiftWeight X θ T t s x :=
  mul_nonneg xp (sum_nonneg fun _ _ => shiftTerm_nn ..)


end
end GoldbachReview
