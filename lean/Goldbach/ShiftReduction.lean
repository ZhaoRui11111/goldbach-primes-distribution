import ShiftError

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

def RemainingForm (X θ T t G B σ : ℝ) :=
  minorForm X θ T t (circleR X G B σ) (circleR X G B σ)

theorem replacement24 (xp : 1 < X) (th : θ ≤ 1/2)
    {P : ℝ} (ch : ChosenBound X θ G B σ P) (tu : |t| ≤ log X^P/(2*X))
    {b : ℝ → ℝ} (bi : IntegrableOn (fun x => b x^2) shiftDomain)
    (bb : X * (∫ x in shiftDomain, b x^2) ≤ 18 * log X^(-G-10))
    (m : ∀ x ∈ shiftDomain, ‖primeWave X x‖ ≤
      b x + circleChosen X G B σ x + circleOther X G B σ x) :
    minorForm X θ (log X^P) t (primeSquare X) (primeSquare X) ≤
      err24 X G + 9 * RemainingForm X θ (log X^P) t G B σ := by
  let V := circleWrap (fun x => b x^2)
  let E := pickedSquare X G B σ
  let R := circleR X G B σ
  have vi := shift_wrap_int bi
  have ei := shift_wrap_int ch.1
  have r : ∀ x, 0 ≤ R x := fun x => le_min (sq_nonneg _) (sq_nonneg _)
  have c : ∀ x, R x ≤ primeSquare X x := fun _ => min_le_left _ _
  have a := shift_compare (R:=R) (U:=V+E) (zero_lt_one.trans xp).le θ (log X^P) t
    (vi.add ei) ((circleWrap_periodic _).add (circleWrap_periodic _))
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (circleR_measurable ..) r c
    (circle_square m)
  obtain ⟨l,k⟩ := minor_wrap_add xp.le th (log X^P) t vi ei
    (circleWrap_periodic _) (circleWrap_periodic _)
  unfold V E pickedSquare at a
  rw [l,k] at a
  obtain ⟨d,e⟩ := shift_err_bound xp th bi bb (log X^P) t
  obtain ⟨p,q⟩ := ch.2 t tu
  unfold err24 RemainingForm
  unfold R at a
  unfold pickedSquare at p q
  linarith only [a,d,e,p,q]

lemma err24_absorb (G : ℝ) :
    ∀ᶠ X : ℝ in atTop, err24 X G ≤ 8000 * log X^(-G-8) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with X xp h
  have lg := log_pos xp
  have k : log (2*X) ≤ 2*log X := by
    rw [log_mul (by norm_num) (by linarith)]
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have e := pow_le_pow_left₀ (log_nonneg (by linarith : (1:ℝ) ≤ 2*X)) k 2
  rw [show -G-8 = 2+(-G-10) by ring,rpow_add lg,rpow_two,err24]
  have u := mul_le_mul_of_nonneg_right (show 18*(6*log (2*X)^2 * 18 + 1)
      ≤ 8000 * log X^2 by nlinarith [one_le_pow₀ h (n:=2)])
    (by positivity : 0 ≤ log X^(-G-10))
  linarith only [u]


end
end GoldbachReview
