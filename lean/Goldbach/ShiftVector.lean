import ShiftColumn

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

abbrev shiftMeasure := volume.restrict shiftDomain
abbrev ShiftSpace := Lp ℂ 2 shiftMeasure

lemma shift_norm (g : ShiftSpace) :
    ‖g‖^2 = ∫ x in shiftDomain, ‖g x‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) g g)]
  exact integral_congr_ae (Eventually.of_forall fun _ =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _).symm)

def shiftScale (X θ T t s x : ℝ) : ℂ := √(shiftWeight X θ T t s x)

lemma shiftScale_sq (xp : 1 ≤ X) (θ T t s x : ℝ) :
    ‖shiftScale X θ T t s x‖^2 = shiftWeight X θ T t s x := by
  rw [shiftScale,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sq_sqrt (shiftWeight_nn (zero_le_one.trans xp) _ _ _ _ _)]

lemma shift_vector (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (f : SourcePoint → ℝ → ℂ) (mf : ∀ z, Measurable (f z))
    (hi : ∀ z, IntegrableOn (fun x => ‖f z x‖^2) shiftDomain) :
    ∃ u : SourcePoint → ShiftSpace, ∀ z,
      ⇑(u z) =ᵐ[shiftMeasure] fun x => shiftScale X θ T t s x * f z x := by
  have sm : Measurable (shiftScale X θ T t s) :=
    Complex.measurable_ofReal.comp (shiftWeight_meas X θ T t s).sqrt
  have l (z) : MemLp (fun x => shiftScale X θ T t s x * f z x) 2 shiftMeasure := by
    apply (memLp_two_iff_integrable_sq_norm (f:=fun x => shiftScale X θ T t s x * f z x)
      (sm.mul (mf z)).aestronglyMeasurable).mpr
    simp only [norm_mul,mul_pow,shiftScale_sq xp]
    exact shift_mul_int xp th ss T t (hi z)
  exact ⟨fun z => (l z).toLp _,fun z => (l z).coeFn_toLp⟩

lemma shift_vector_norm (xp : 1 ≤ X) (θ T t s : ℝ) {f : ℝ → ℂ} {u : ShiftSpace}
    (h : ⇑u =ᵐ[shiftMeasure] fun x => shiftScale X θ T t s x * f x) :
    ‖u‖^2 = shiftForm X θ T t s (fun x => ‖f x‖^2) := by
  rw [shift_norm,shiftForm]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx,norm_mul,mul_pow,shiftScale_sq xp]


end
end GoldbachReview
