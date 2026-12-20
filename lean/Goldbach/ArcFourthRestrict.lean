import ArcFourthMellin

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


variable {V : ℤ → ℝ → ℂ} {R T : Set ℝ}

def arcResponseB (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (f q : ℕ) [NeZero f] [NeZero q] (J : ℕ) (X : ℝ)
    (u : Indices s) (K : ℤ → ℝ → ℂ) (t : ℝ) :=
  ∑ x : ZMod q, ‖arcResponse q (sampleLayer f J s k a hc X u) (boxCoeff s k a c X) K x t‖^4

lemma arc_layer_mono [NeZero q] [NeZero f]
    (r : R ⊆ T) (v : T ⊆ compactRange)
    (ck : ∀ j : ℤ, ContinuousOn (V j) compactRange)
    (e : ∀ j : ℤ, Set.EqOn (K j) (V j) R) (m : MeasurableSet R) :
    arcLayerIntegral s k a hc f q J X u K (volume.restrict R) ≤
      arcLayerIntegral s k a hc f q J X u V (volume.restrict T) := by
  let Z := fun k' => arcResponseB s k a hc f q J X u k'
  have cv : ContinuousOn (Z V) compactRange := by
    refine continuousOn_finsetSum _ fun b _ => ContinuousOn.pow (ContinuousOn.norm ?_) _
    exact continuousOn_finsetSum _ fun z _ => continuousOn_const.mul (ck z.2)
  have pos : ∀ t, 0 ≤ Z V t := fun _ => sum_nonneg (fun _ _ => by positivity)
  have eq : Set.EqOn (Z K) (Z V) R := by
    intro t ht
    unfold Z arcResponseB arcResponse
    simp only [fun j => e j ht]
  exact (setIntegral_congr_fun m eq).trans_le
    (setIntegral_mono_set (cv.integrableOn_Icc.mono_set v) (Filter.Eventually.of_forall pos)
      (Filter.Eventually.of_forall (fun _ h => r h)))

theorem arc_total_mono (r : R ⊆ T) (v : T ⊆ compactRange)
    (ck : ∀ j : ℤ, ContinuousOn (V j) compactRange)
    (e : ∀ j : ℤ, Set.EqOn (K j) (V j) R) (m : MeasurableSet R) :
    arcRestTotal s k a hc X F B σ K (volume.restrict R) ≤
      arcRestTotal s k a hc X F B σ V (volume.restrict T) := by
  refine sum_le_sum fun n _ => sum_le_sum fun i _ => ?_
  unfold arcRestAt
  split
  · exact sum_le_sum fun _ _ => arc_layer_mono r v ck e m
  · exact le_rfl

end
end GoldbachReview
