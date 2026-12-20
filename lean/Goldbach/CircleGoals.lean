import MinorSet
import MajorBoth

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


/-- Period one has mass one. Here d is the reduced denominator of the shift,
    and θ is reserved for the distribution level. -/
def minorForm (X θ T t : ℝ) (U V : ℝ → ℝ) :=
  X * ∑ d ∈ moduli X θ, ∑ a ∈ range d with a.Coprime d,
    (tau d)⁻¹ * ∫ x in Set.Ioc (0:ℝ) 1 ∩ minorSet X T d, U x * V (x + (a:ℝ)/d + t)

def primeSquare (X x : ℝ) := ‖primeWave X x‖^2

theorem minor_integrable (X T t : ℝ) (d a : ℕ) :
    IntegrableOn (fun x => primeSquare X x * primeSquare X (x + (a:ℝ)/d + t))
      (Set.Ioc (0:ℝ) 1 ∩ minorSet X T d) := by
  have p : Continuous (primeSquare X) := by
    unfold primeSquare
    simp_rw [primeWave_eq]
    unfold e
    fun_prop
  have h : Continuous (fun x => primeSquare X x * primeSquare X (x + (a:ℝ)/d + t)) :=
    p.mul (p.comp (show Continuous (fun x : ℝ => x+(a:ℝ)/d+t) by fun_prop))
  exact h.integrableOn_Icc.mono_set (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self)

/-- Open target (2). P is chosen before X and before any modulation. -/
def MinorGoal (θ G P : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, let T := log X^P; ∀ t : ℝ, |t| ≤ T/(2*X) →
      minorForm X θ T t (primeSquare X) (primeSquare X) ≤ C * log X^(-G)

/-- Modulation acts on the residue-constrained column. For N in rows X
    the cutoff 0 < n,N-n ≤ 2X is automatic on positive summands. -/
def fullLambda (N q a : ℕ) (t : ℝ) :=
  ∑ n ∈ Icc 1 N with n ≡ a [MOD q],
    (ArithmeticFunction.vonMangoldt n:ℂ) * (ArithmeticFunction.vonMangoldt (N-n):ℂ) *
    e (t*n)

def fullPrediction (N q : ℕ) (t : ℝ) :=
  ((singular N / admissibleCount N q : ℝ):ℂ) * ∫ y in (0:ℝ)..N, e (t*y)

def fullErrors (t : ℝ) (_X : ℝ) (N q : ℕ) (d : ℝ) : Prop :=
  ∀ a, admissible N q a → ‖fullLambda N q a t - fullPrediction N q t‖ ≤ d

/-- Open full-length input to the interval-recovery step. The common bound
    is uniform in t, while the row majorants may depend on t. -/
def FullRowGoal (θ A b P : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ log X^P/(2*X) →
    rowEstimate (fullErrors t) X θ b (C*X/log X^(A+2))

theorem fullPrediction_zero (N q : ℕ) :
    fullPrediction N q 0 = (predicted N q (Set.Ioo 0 (N:ℝ)):ℂ) := by
  simp [fullPrediction,predicted,Real.volume_real_Ioo,e]


end
end GoldbachReview
