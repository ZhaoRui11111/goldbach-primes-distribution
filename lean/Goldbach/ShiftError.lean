import ShiftEndpoint
import ShiftReplace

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

def err24 (X G : ℝ) := 18 * (6*log (2*X)^2 * (18 * log X^(-G-10)) + log X^(-G-10))

lemma shift_err_bound (xp : 1 < X) (th : θ ≤ 1/2)
    {b : ℝ → ℝ} (bi : IntegrableOn (fun x => b x^2) shiftDomain)
    (bb : X * (∫ x in shiftDomain, b x^2) ≤ 18 * log X^(-G-10)) (T t : ℝ) :
    let V := circleWrap (fun x => b x^2)
    let H := 6*log (2*X)^2 * (18 * log X^(-G-10))
    minorForm X θ T t V (primeSquare X) ≤ H ∧
      minorForm X θ T t (primeSquare X) V ≤ H := by
  obtain ⟨l,r⟩ := shift_minor xp.le th T t (circleWrap_periodic _) (shift_wrap_int bi)
  rw [shift_wrap] at l r
  have h := mul_le_mul_of_nonneg_left bb (by positivity : 0 ≤ 6*log (2*X)^2)
  exact ⟨l.trans_le ((shift_upper xp.le th (.inl rfl) T t bi (fun _ => sq_nonneg _)).trans h),
    r.trans_le ((shift_upper xp.le th (.inr rfl) T t bi (fun _ => sq_nonneg _)).trans h)⟩

lemma minor_wrap_add (xp : 1 ≤ X) (th : θ ≤ 1/2) (T t : ℝ)
    {V : ℝ → ℝ} (hi : IntegrableOn U shiftDomain) (ki : IntegrableOn V shiftDomain)
    (per : Function.Periodic U 1) (per' : Function.Periodic V 1) :
    minorForm X θ T t (U+V) (primeSquare X) =
      minorForm X θ T t U (primeSquare X) + minorForm X θ T t V (primeSquare X) ∧
    minorForm X θ T t (primeSquare X) (U+V) =
      minorForm X θ T t (primeSquare X) U + minorForm X θ T t (primeSquare X) V := by
  have eq (s : ℝ) (ss : s = 1 ∨ s = -1) :
      shiftForm X θ T t s (U+V) = shiftForm X θ T t s U + shiftForm X θ T t s V := by
    simp only [shiftForm,Pi.add_apply,mul_add]
    exact integral_add (shift_mul_int xp th ss T t hi) (shift_mul_int xp th ss T t ki)
  have a := shift_minor xp th T t per hi
  have b := shift_minor xp th T t per' ki
  have c := shift_minor xp th T t (per.add per') (hi.add ki)
  rw [c.1,c.2,a.1,a.2,b.1,b.2,eq 1 (.inl rfl),eq (-1) (.inr rfl)]
  exact ⟨le_rfl.antisymm le_rfl,le_rfl.antisymm le_rfl⟩


end
end GoldbachReview
