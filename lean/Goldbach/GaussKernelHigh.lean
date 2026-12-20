import GaussArcWeight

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

variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X W B F G t : ℝ} {j : ℤ}

lemma gauss_nonstationary (xp : 0 < X) (wp : 0 < W) (wu : W ≤ 3072*X)
    (fp : 1 ≤ F) (tu : |t| ≤ 2*F)
    (l : 64*2*3072*exp 64 ≤ log X^B)
    (h : (windowHeight X F B:ℝ) < |(j:ℝ)|) :
    64*|t*(W/X)| * exp 64 ≤ |(j:ℝ)| := by
  have p : 0 < F := by linarith
  have tb : |t*(W/X)| ≤ 2*F*3072 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < W/X)]
    exact mul_le_mul tu ((div_le_iff₀ xp).mpr wu) (by positivity) (by positivity)
  calc
    _ ≤ 64*(2*F*3072) * exp 64 := by gcongr
    _ = F * (64*2*3072*exp 64) := by ring
    _ ≤ F * log X^B := mul_le_mul_of_nonneg_left l p.le
    _ ≤ _ := (Nat.le_ceil _).trans h.le

/-- The constant is independent of B,G. The power is precisely twice the
    reciprocal-width exponent, uniform over all effective boxes. -/
theorem prime_kernel_high :
    ∃ C : ℝ, 0 < C ∧ ∀ G : ℝ, 0 ≤ G → ∀ B : ℝ, 0 < B → ∀ᶠ X : ℝ in atTop,
      ∀ W F t : ℝ, 0 < W → W ≤ 3072*X → 1 ≤ F → |t| ≤ 2*F →
        ∀ j : ℤ, (windowHeight X F B:ℝ) < |(j:ℝ)| →
          ‖arcKernel (primeCutoff_smooth (primeWidth X G)) X W j t‖ ≤
            C * log X ^ (4*G+80) / (j:ℝ)^2 := by
  obtain ⟨D,p,d⟩ := prime_arc_two
  refine ⟨2^67*D,by positivity,fun G g B b => ?_⟩
  filter_upwards [eventually_gt_atTop 1,primeWidth_bounds g,
    ((tendsto_rpow_atTop b).comp tendsto_log_atTop).eventually
      (eventually_ge_atTop (64*2*3072*exp 64)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X xp v h l
  intro W F t wp wu fp tu j hj
  have q : 0 < X := by linarith
  obtain ⟨u⟩ := d X W _ q wp wu v.1 v.2.1
  have jp : 1 ≤ |(j:ℝ)| :=
    (one_le_mul_of_one_le_of_one_le fp (one_le_rpow l b.le)).trans
      ((Nat.le_ceil _).trans hj.le)
  refine (arcKernel_high (primeCutoff_smooth _) u jp
    (gauss_nonstationary q wp wu fp tu h hj)).trans_eq ?_
  rw [primeWidth,rpow_neg (log_pos xp).le,inv_pow,div_inv_eq_mul,← rpow_mul_natCast (log_pos xp).le,
    show (2*G+40)*((2:ℕ):ℝ) = 4*G+80 by push_cast; ring,← mul_assoc]

end
end GoldbachReview
