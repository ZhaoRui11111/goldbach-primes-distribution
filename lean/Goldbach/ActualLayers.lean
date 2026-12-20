import BoxOutcome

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
open scoped ArithmeticFunction.zeta

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B A h δ : ℝ} {n L U r : ℕ}

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {v : ℕ → ℝ}


/-- The conductor and F determine h and J. No candidate sample sets,
    auxiliary thresholds, height estimates or layer data are supplied. -/
def ActualLayers (B X δ θ ν σ K : ℝ) : Prop :=
  ∀ {q : ℕ} [NeZero q] {F : ℝ}, 1 ≤ F → (q:ℝ)*F ≤ X^(1/2:ℝ) →
    ∀ (η : ℝ) {r : ℕ}, r < 5 →
    ((activeSet (slots r) (depth X) X η).card:ℝ) ≤ (8*(1+log X))^10 ∧
    ∀ u ∈ activeSet (slots r) (depth X) X η,
      BoxOutcome q (windowHeight X F B) (slots r) (extendIndex u)
        (ingredients (muCut X) r) standardCutoff_smooth X (q*F) δ θ ν σ K

theorem actualLayers_of_processed {θ ν σ : ℝ} (bp : 0 ≤ B) (dp : 0 < δ)
    (du : δ ≤ 1/2) (p : ∀ᶠ X in atTop, processedLayers ℕ standardCutoff_smooth X δ θ ν σ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X in atTop, ActualLayers B X δ θ ν σ K := by
  obtain ⟨K,kp,t⟩ := cutoffLogBudget standardCutoff_smooth
  refine ⟨K,kp,?_⟩
  filter_upwards [eventuallyAllowance dp du,window_eventually bp dp,
    logScale_le_eventually kp,p] with X a hw ax v
  intro q inst F fp big η r hr
  obtain ⟨la,b⟩ := t X a.scale
  refine ⟨active_count_log (slots_small hr) a.scale η,?_⟩
  intro u hu
  exact box_outcome (hw q F fp big) a v la ax b (mem_filter.mp hu).2 (slots_small hr)
    (fun i _ => ingredients_kind _ _ i)

theorem baseActual (bp : 0 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X in atTop, ActualLayers B X (1/1000000) (3/7)
      (43/100) (9/3200) K :=
  actualLayers_of_processed bp (by norm_num) (by norm_num) (baseProcessed ℕ standardCutoff_smooth)

theorem improvedActual (bp : 0 ≤ B) {θ : ℝ} (t : θ < 1/2) :
    ∃ ν δ σ K : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ 0 < δ ∧ 0 < σ ∧
      σ = min (3/64) (1-2*ν)/2 ∧ 1 ≤ K ∧
      ∀ᶠ X in atTop, ActualLayers B X δ θ ν σ K := by
  obtain ⟨ν,δ,σ,u,n,dp,sp,e,ds,ev⟩ := improvedEventually ℕ t
  have pv : ∀ᶠ X in atTop, processedLayers ℕ standardCutoff_smooth X δ θ ν σ := by
    filter_upwards [eventuallyAllowance dp ds,
      eventuallyWeightBudget standardCutoff_smooth dp,ev] with X a b l
    exact processLayers standardCutoff_smooth a b (poissonTransfer a l)
  obtain ⟨K,kp,v⟩ := actualLayers_of_processed bp dp ds pv
  exact ⟨ν,δ,σ,K,u,n,dp,sp,e,kp,v⟩

def oscillatingTest (w : ℝ → ℂ) (ξ t : ℝ) := w t * e (ξ*t)

lemma oscillatingTest_smooth {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (ξ : ℝ) :
    ContDiff ℝ ∞ (oscillatingTest w ξ) := by
  unfold oscillatingTest e
  have l : ContDiff ℝ ∞ (fun t : ℝ => (↑(ξ*t):ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      complex_lift (contDiffAt_const.mul contDiffAt_id)
  exact hw.mul (((contDiff_const.mul l).mul contDiff_const).cexp)

omit [NeZero q] in
theorem oscillatingSeries {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (x : 0 < X) (χ : DirichletCharacter ℂ q) (ξ : ℝ) :
    HasSum (combinedMode χ (oscillatingTest_smooth hw ξ) X η standardCutoff)
      ((∑ n ∈ Icc 1 ⌊3*X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ)*
        (χ n * (w (n/X) * e (ξ*(n/X))))) / (X:ℂ)) :=
  mangoldtSeries (oscillatingTest_smooth hw ξ)
    (fun t h => v t (left_ne_zero_of_mul h)) x χ standardCutoff

end
end GoldbachReview
