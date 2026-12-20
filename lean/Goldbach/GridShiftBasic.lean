import MinorSet
import ConductorMultiples

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

namespace GoldbachReview

open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open MeasureTheory



variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

def gridCost (X T Q : ℝ) := 4/√T + 4*(1+log X)^2*Q^2/X

/-- One reduced shift after fixing the common divisor g. -/
structure GridLine (q g : ℕ) (Q : ℝ) (p : ℕ × ℕ) (v : ℝ) : Prop where
  dp : 0 < p.1
  bound : (p.1:ℝ) ≤ Q
  small : p.2 < p.1
  reduced : p.2.Coprime p.1
  gcd : q.gcd p.1 = g
  point : ∃ a : ℤ, v = (a:ℝ)/q - (p.2:ℝ)/p.1

lemma GridLine.gpos (h : GridLine q g Q p x) : 0 < g := by
  rw [← h.gcd]
  exact Nat.gcd_pos_of_pos_right _ h.dp

lemma GridLine.cancel (h : GridLine q g Q p x) : g * (p.1/g) = p.1 :=
  Nat.mul_div_cancel' (h.gcd ▸ Nat.gcd_dvd_right _ _)

lemma GridLine.recip (h : GridLine q g Q p x) : g * (q/g) = q :=
  Nat.mul_div_cancel' (h.gcd ▸ Nat.gcd_dvd_left _ _)

lemma GridLine.npos (h : GridLine q g Q p x) : 0 < p.1/g :=
  Nat.pos_of_mul_pos_left (h.cancel.symm ▸ h.dp : 0 < g * (p.1/g))

lemma GridLine.coprime (h : GridLine q g Q p x) :
    (p.1/g).Coprime ((q/g)*p.2) := by
  have a : (q/g).Coprime (p.1/g) := by
    rw [← h.gcd]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ h.dp)
  exact a.symm.mul_right (h.reduced.of_dvd_right ⟨g,by rw [mul_comm,h.cancel]⟩).symm

lemma GridLine.equation (qp : 0 < q) (h : GridLine q g Q p x) :
    ∃ a : ℤ, x * q * (↑(p.1/g):ℝ) = (a:ℝ) * ↑(p.1/g) - (↑(q/g):ℝ) * p.2 := by
  obtain ⟨a,ha⟩ := h.point
  refine ⟨a,?_⟩
  have e : (p.1:ℝ) * ↑(q/g) = (q:ℝ) * ↑(p.1/g) := by
    exact_mod_cast (show p.1 * (q/g) = q * (p.1/g) by
      calc
        _ = g * (p.1/g) * (q/g) := by rw [h.cancel]
        _ = _ := by rw [mul_right_comm,h.recip])
  have dp := h.dp
  rw [ha]
  field_simp
  linear_combination p.2 * e

end
end GoldbachReview
