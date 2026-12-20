import ArcFourthSegment
import KernelSeries

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open Real
variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}


open LixiangAnalyticNumberTheory.SieveMethods

variable {w χ : ℝ → ℂ} {C D : ℝ}

def arcProfile (w χ : ℝ → ℂ) (X W r : ℝ) (j : ℤ) (t : ℝ) :=
  χ t * ∫ y : ℝ, logTest w X W (y - log t/32) * e (((-j:ℤ):ℝ)*y) *
    e (r*(W/X*exp (32*y)))

lemma arc_profile_factor (hw : ContDiff ℝ ∞ w) (X W r : ℝ) (j : ℤ)
    {t : ℝ} (tp : 0 < t) (win : χ t = 1) :
    arcKernel hw X W j (r*t) = arcRemod (arcProfile w χ X W r) j t := by
  rw [arcKernel_integral,← integral_sub_right_eq_self _ (log t/32),
    arcRemod,arcProfile,win,one_mul,← integral_mul_const]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  have exp_eq : exp (32*(y-log t/32)) = exp (32*y)/t := by
    rw [show 32*(y-log t/32) = 32*y - log t by ring,exp_sub,exp_log tp]
  rw [exp_eq,show r*t*(W/X*(exp (32*y)/t)) = r*(W/X*exp (32*y)) by field_simp,
    show (((-j:ℤ):ℝ)*(y-log t/32)) = ((-j:ℤ):ℝ)*y + log t/32*j by push_cast; ring,
    e_add,tone_eq,zero_mul,sub_zero]
  ring

/-- The signed high-frequency segment. All dependence on t in the
    demodulated integrand is through χ(t) and the translated smooth weight. -/
theorem BoxSelection.arc_signed (b : BoxSelection s k a hc X F B δ θ ν σ A C)
    (xp : 1 < X) (fp : 1 ≤ F) (hw : ContDiff ℝ ∞ w)
    (r : ℝ) (win : ∀ t ∈ Set.Icc (1:ℝ) 2, χ t = 1)
    (smooth : ∀ j : ℤ, Smooth3 (arcProfile w χ X (volumeScale s k) r j) (D/√F)) :
    F * arcRestTotal s k a hc X F B σ
      (fun j t => arcKernel hw X (volumeScale s k) j (r*t)) (volume.restrict (Set.Icc 1 2)) ≤
      arcLoss X (arcMellinCost D) * (log X ^ C * X^(-(ν+θ)/2)) := by
  refine b.arc_segment xp fp smooth ?_
  intro j t ht
  exact arc_profile_factor hw _ _ r j (zero_lt_one.trans_le ht.1) (win t ht)

end
end GoldbachReview
