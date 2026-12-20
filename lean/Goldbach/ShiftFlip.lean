import ShiftForm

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

lemma shift_int (h : Function.Periodic U 1) (hi : IntegrableOn U shiftDomain) (a : ℝ) :
    IntegrableOn (fun x => U (x+a)) shiftDomain := by
  have k : IntervalIntegrable U volume 0 (0+1) := by
    rw [zero_add,intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hi
  have m := (h.intervalIntegrable one_ne_zero k (0+a) (1+a)).comp_add_right a
  rw [add_sub_cancel_right,add_sub_cancel_right,
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at m
  exact m

def shiftProbe (X T t s : ℝ) (U : ℝ → ℝ) (p : ℕ × ℕ) (x : ℝ) :=
  if x + -turn t s p ∈ shiftGate X T t s p then (tau p.1)⁻¹ * U (x + -turn t s p) else 0

lemma shiftTerm_period (X T t s : ℝ) (dp : 0 < p.1) :
    Function.Periodic (shiftTerm X T t s p) 1 := by
  intro x
  have e : x+1 ∈ shiftGate X T t s p ↔ x ∈ shiftGate X T t s p := by
    by_cases h : s = 1 <;> simp only [shiftGate,Set.mem_ofPred_eq,h,↓reduceIte,
      show x+1+turn t s p=x+turn t s p+1 by ring,minor_period _ _ _ dp]
  simp only [shiftTerm,e,show x+1+turn t s p=x+turn t s p+1 by ring,primeSquare_period X (x+turn t s p)]

lemma shift_flip_term (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (per : Function.Periodic U 1) (hi : IntegrableOn U shiftDomain)
    (hp : p ∈ shifts X θ) :
    let g := fun x => primeSquare X x * shiftProbe X T t s U p x
    IntegrableOn g shiftDomain ∧ (∫ x in shiftDomain, g x) =
      ∫ x in shiftDomain, shiftTerm X T t s p x * U x := by
  let f := fun x => shiftTerm X T t s p x * U x
  have h : Function.Periodic f 1 :=
    (shiftTerm_period X T t s (p:=p) (mem_Icc.mp (shifts_mem.mp hp).1).1).mul per
  have m : IntegrableOn f shiftDomain := by
    apply Integrable.bdd_mul hi (shiftTerm_meas X T t s p).aestronglyMeasurable
      (c:=shiftCap X/X)
    have nn : 0 < X := zero_lt_one.trans_le xp
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (shiftTerm_nn ..),le_div_iff₀ nn,mul_comm]
    exact (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun p => shiftTerm X T t s p x) (fun _ _ => shiftTerm_nn ..) hp)
      nn.le).trans (shiftTerm_cap xp th ss t T x)
  have z : (fun x => primeSquare X x * shiftProbe X T t s U p x) =
      fun x => f (x + -turn t s p) := by
    funext x
    simp only [f,shiftProbe,shiftTerm,neg_add_cancel_right]
    split <;> ring
  dsimp only
  rw [z]
  exact ⟨shift_int h m _,shift_integral h _⟩

lemma shift_probe_gate (ss : s = 1 ∨ s = -1) (u : |t| ≤ T/(2*X)) (dp : 0 < p.1)
    (m : x + -turn t s p ∈ shiftGate X T t s p) :
    x + -s*t ∈ minorAway p.1 T (T/(2*X)) := by
  rcases ss with rfl | rfl
  · have a : x + -turn t 1 p ∈ minorSet X T p.1 := by simpa [shiftGate] using m
    have b := minor_add dp a (p.2:ℤ)
    rw [Int.cast_natCast,show x + -turn t 1 p + (p.2:ℝ)/p.1 = x + -1*t by
      unfold turn; ring] at b
    simpa using minor_half (t:=0) b
      (by rw [abs_zero]; exact (abs_nonneg _).trans u)
  · have a : x ∈ minorSet X T p.1 := by
      norm_num [shiftGate] at m
      exact m
    simpa using minor_half a u


end
end GoldbachReview
