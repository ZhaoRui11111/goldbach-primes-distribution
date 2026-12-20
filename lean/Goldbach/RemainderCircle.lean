import RemainderBudget
import BandCircle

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
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}
variable {G δ ν σ A C : ℝ}

variable {ε : ℝ}

def FourthBound (X G B σ ρ ε : ℝ) : Prop :=
  IntegrableOn (fun x => circleOther X G B σ x ^ 4) shiftDomain ∧
  X * (∫ x in shiftDomain, circleOther X G B σ x ^ 4) ≤ X^(-ρ+ε)

/-- The cost of the divisor multiplicity and every fixed logarithmic loss
    is absorbed without sacrificing the entire exponent gap. -/
theorem remainder23 (gp : 0 ≤ G) (cp : 0 ≤ C)
    (r : ∀ᶠ X in atTop, GaussReduction X G B δ θ ν σ A C) (ep : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, FourthBound X G B σ ((ν+θ)/2) ε := by
  obtain ⟨D₁,D₂,p,q,b⟩ := band23
  filter_upwards [r,tau_polynomial (by positivity : 0 < ε/6) (by norm_num : (0:ℝ)<1/2),
    band_cost_absorb p q gp cp ep ((ν+θ)/2)] with X h m k
  obtain ⟨i,j⟩ := b h m
  rw [neg_div] at j
  exact ⟨i,j.trans k⟩

lemma circleR_nonneg (X G B σ x : ℝ) : 0 ≤ circleR X G B σ x :=
  le_min (sq_nonneg _) (sq_nonneg _)

lemma circleR_periodic (X G B σ : ℝ) : Function.Periodic (circleR X G B σ) 1 := by
  intro x
  unfold circleR
  rw [circleWrap_periodic _ x,show ‖primeWave X (x+1)‖^2 = ‖primeWave X x‖^2 from
    primeSquare_period X x]

lemma remainder_square {ρ : ℝ} (xp : 1 < X) (h : FourthBound X G B σ ρ ε) :
    IntegrableOn (fun x => circleR X G B σ x ^ 2) shiftDomain ∧
    X * (∫ x in shiftDomain, circleR X G B σ x ^ 2) ≤ X^(-ρ+ε) := by
  have m (x) (hx : x ∈ shiftDomain) :
      circleR X G B σ x ^ 2 ≤ circleOther X G B σ x ^ 4 := by
    refine (pow_le_pow_left₀ (circleR_nonneg ..) (min_le_right _ _) 2).trans_eq ?_
    rw [circleWrap,periodPoint_self hx,← pow_mul]
  have i : IntegrableOn (fun x => circleR X G B σ x ^ 2) shiftDomain := by
    refine Integrable.mono' h.1 ((circleR_measurable ..).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact m x hx
  exact ⟨i,(mul_le_mul_of_nonneg_left (setIntegral_mono_on i h.1 measurableSet_Ioc m)
    (zero_lt_one.trans xp).le).trans h.2⟩


end
end GoldbachReview
