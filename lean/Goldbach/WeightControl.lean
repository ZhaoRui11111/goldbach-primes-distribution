import SlopeBounds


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

structure Smooth3 (a : ℝ → ℂ) (D : ℝ) where
  d : ℝ → ℂ
  b : ℝ → ℂ
  c : ℝ → ℂ
  w : Weight a d
  w₁ : Weight d b
  w₂ : Weight b c
  z : Vanish a
  z₁ : Vanish d
  bounds : ∀ x ∈ compactRange, ‖a x‖ ≤ D ∧ ‖d x‖ ≤ D ∧ ‖b x‖ ≤ D ∧ ‖c x‖ ≤ D

variable {a : ℝ → ℂ} {D : ℝ}

/-- Derivatives of the transferred amplitude up to the second order. -/
def stepD (j : ℤ) (a d b : ℝ → ℂ) (x : ℝ) :=
  b x + (d x * logSlope j x + a x * slopeOne j x)

def stepDD (j : ℤ) (a d b c : ℝ → ℂ) (x : ℝ) :=
  c x + ((b x * logSlope j x + d x * slopeOne j x) +
    (d x * slopeOne j x + a x * slopeTwo j x))

lemma stepD_weight (j : ℤ) {d b : ℝ → ℂ} (w : Weight a d) (v : Weight d b) :
    Weight (transfer j a d) (stepD j a d b) := by
  constructor
  · intro x hx
    exact (v.slope x hx).add ((w.slope x hx).mul (slope_one j hx))
  · exact v.cont.add ((w.cont.mul (fun _ h => (slope_one j h).continuousAt.continuousWithinAt)).add
      (w.continuous.mul (fun _ h => (slope_two j h).continuousAt.continuousWithinAt)))

lemma stepDD_weight (j : ℤ) (w : Smooth3 a D) :
    Weight (stepD j a w.d w.b) (stepDD j a w.d w.b w.c) := by
  constructor
  · intro x hx
    exact (w.w₂.slope x hx).add (((w.w₁.slope x hx).mul (slope_one j hx)).add
      ((w.w.slope x hx).mul (slope_two j hx)))
  · have g : ContinuousOn (logSlope j) compactRange :=
      fun _ h => (slope_one j h).continuousAt.continuousWithinAt
    have h : ContinuousOn (slopeOne j) compactRange :=
      fun _ hx => (slope_two j hx).continuousAt.continuousWithinAt
    exact w.w₂.cont.add (((w.w₁.cont.mul g).add (w.w.cont.mul h)).add
      ((w.w.cont.mul h).add (w.w.continuous.mul (slope_cont j))))

lemma stepD_bound (j : ℤ) {d b : ℝ → ℂ} {x : ℝ} (hx : x ∈ compactRange)
    (u : ‖a x‖ ≤ D) (v : ‖d x‖ ≤ D) (w : ‖b x‖ ≤ D) :
    ‖stepD j a d b x‖ ≤ 33*D*(hScale j:ℝ) := by
  obtain ⟨s,t,_⟩ := slope_bounds j hx
  have dp := (norm_nonneg _).trans u
  have tr := norm_add_le (d x * logSlope j x) (a x * slopeOne j x)
  rw [norm_mul,norm_mul] at tr
  unfold stepD
  refine (norm_add_le ..).trans ?_
  have t₁ := mul_le_mul v s (norm_nonneg _) dp
  have t₂ := mul_le_mul u t (norm_nonneg _) dp
  linarith [le_mul_of_one_le_right dp (height_one j)]

lemma transfer_bound (j : ℤ) {d : ℝ → ℂ} {x : ℝ} (hx : x ∈ compactRange)
    (u : ‖a x‖ ≤ D) (v : ‖d x‖ ≤ D) :
    ‖transfer j a d x‖ ≤ 17*D*(hScale j:ℝ) := by
  have dp := (norm_nonneg _).trans u
  unfold transfer
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  have t := mul_le_mul u (slope_bounds j hx).1 (norm_nonneg _) dp
  linarith [le_mul_of_one_le_right dp (height_one j)]

lemma first_control (j : ℤ) (w : Smooth3 a D) {x : ℝ} (hx : x ∈ compactRange) :
    ‖transfer j a w.d x‖ ≤ 65*D*(hScale j:ℝ) ∧
    ‖stepD j a w.d w.b x‖ ≤ 65*D*(hScale j:ℝ) ∧
    ‖stepDD j a w.d w.b w.c x‖ ≤ 65*D*(hScale j:ℝ) := by
  obtain ⟨u,v,y,z⟩ := w.bounds x hx
  have dp := (norm_nonneg _).trans u
  have pp : 0 ≤ D*(hScale j:ℝ) := by positivity
  refine ⟨(transfer_bound j hx u v).trans (by linarith),
    (stepD_bound j hx u v y).trans (by linarith), ?_⟩
  obtain ⟨s,t,l⟩ := slope_bounds j hx
  have prod {a b : ℂ} (a₁ : ‖a‖ ≤ D) (b₁ : ‖b‖ ≤ 16*(hScale j:ℝ)) :
      ‖a*b‖ ≤ D*(16*(hScale j:ℝ)) := by
    rw [norm_mul]; exact mul_le_mul a₁ b₁ (norm_nonneg _) dp
  unfold stepDD
  have plus {a b : ℂ} {r s : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) :
      ‖a+b‖ ≤ r+s := (norm_add_le ..).trans (add_le_add ha hb)
  refine (plus z (plus (plus (prod y s) (prod v t)) (plus (prod v t) (prod u l)))).trans ?_
  linarith [le_mul_of_one_le_right dp (height_one j)]

/-- Reduces all analytic weight hypotheses to ordinary C³ bounds. -/
def Smooth3.twice (w : Smooth3 a D) (j : ℤ) : Twice a j (2145*D) := by
  let d₁ := stepD j a w.d w.b
  let d₁' := stepDD j a w.d w.b w.c
  let d₂ := stepD j (transfer j a w.d) d₁ d₁'
  have v := stepD_weight j w.w w.w₁
  have t := stepDD_weight j w
  have top : (4:ℝ) ∈ compactRange := by constructor <;> norm_num
  have dp := (norm_nonneg _).trans (w.bounds 4 top).1
  refine ⟨w.d,d₁,d₂,w.w,v,stepD_weight j v t,w.z,?_,?_,?_,?_⟩
  · exact ⟨by rw [transfer,w.z.left,w.z₁.left,zero_mul,add_zero],
      by rw [transfer,w.z.right,w.z₁.right,zero_mul,add_zero]⟩
  · exact fun x hx => (w.bounds x hx).2.1.trans (by linarith)
  · obtain ⟨u,r,_⟩ := first_control j w top
    refine (transfer_bound j top u r).trans ?_
    nlinarith [show 0 ≤ D*(hScale j:ℝ)^2 by positivity]
  · intro x hx
    obtain ⟨u,r,h⟩ := first_control j w hx
    exact (stepD_bound j hx u r h).trans_eq (by ring)

theorem Smooth3.decay (w : Smooth3 a D) (j : ℤ) (u : ℝ) :
    ‖oscIntegral a j u‖ ≤ 10982400*D/(√(hScale j:ℝ)*(1+|u|/(hScale j:ℝ))^2) := by
  have dp := (norm_nonneg _).trans (w.bounds 4 (by constructor <;> norm_num)).1
  exact ((w.twice j).decay (by positivity) u).trans_eq (by ring)

end
end GoldbachReview
