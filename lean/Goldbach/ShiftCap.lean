import ShiftWeight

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

lemma primeSquare_neg (X x : ℝ) : primeSquare X (-x) = primeSquare X x := by
  have h : primeWave X (-x) = conj (primeWave X x) := by
    rw [primeWave_eq,primeWave_eq,map_div₀,map_sum]
    simp only [map_mul,Complex.conj_ofReal,← Complex.star_def,← e_neg,mul_neg]
  simp [primeSquare,h]

def shiftCap (X : ℝ) := 6*X*log (2*X)^2

lemma shiftTurn_square (X x t : ℝ) (h : s = 1 ∨ s = -1) (p : ℕ × ℕ) :
    primeSquare X (x + turn t s p) =
      primeSquare X (s*x+t+(p.2:ℝ)/p.1) := by
  unfold turn
  rcases h with rfl|rfl
  · congr 1; ring
  · rw [← primeSquare_neg X (x+_)]
    congr 1
    ring

lemma shiftTerm_cap (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (t T x : ℝ) :
    X * (∑ p ∈ shifts X θ, shiftTerm X T t s p x) ≤ shiftCap X := by
  have h : 0 < X := by linarith
  have mx : (⌊X^θ⌋₊:ℝ) ≤ √X := by
    rw [sqrt_eq_rpow]
    exact (Nat.floor_le (by positivity)).trans (rpow_le_rpow_of_exponent_le xp th)
  have sq := (pow_le_pow_left₀ (by positivity) mx 2).trans_eq (sq_sqrt h.le)
  have g : (∑ p ∈ shifts X θ, shiftTerm X T t s p x) ≤ fareyMass ⌊X^θ⌋₊ (primeWave X) (s*x+t) := by
    rw [shifts_sum]
    refine sum_le_sum fun d hd => sum_le_sum fun a ha => ?_
    change _ ≤ primeSquare X (s*x+t+(a:ℝ)/d)
    rw [← shiftTurn_square X x t ss (d,a)]
    unfold shiftTerm primeSquare
    split
    · exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀
        (tau_ge_one_major (mem_Icc.mp hd).1))
    · exact sq_nonneg _
  refine (mul_le_mul_of_nonneg_left (g.trans (translation_mass xp _ _)) h.le).trans ?_
  calc
    _ ≤ X * ((2*X+X) * (2*log (2*X)^2/X)) := by gcongr
    _ = shiftCap X := by unfold shiftCap; field_simp; ring

lemma shiftWeight_bound (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1) (t T x : ℝ) :
    shiftWeight X θ T t s x ≤ shiftCap X := shiftTerm_cap xp th ss t T x


end
end GoldbachReview
