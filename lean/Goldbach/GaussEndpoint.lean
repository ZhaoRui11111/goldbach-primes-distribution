import GaussBudget
import ArcTiles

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

variable {X G B η θ ν δ σ A C x : ℝ} {i : ℕ}

/-- The two remaining error terms are the high-frequency tail and
    the contribution of deleted tiny coefficients, for the assigned tile. -/
def tileComparison (q a i : ℕ) [NeZero q] (X η B σ x : ℝ) : Prop :=
  let ξ := arcOffsetX X (q,a) x
  let F := (2:ℝ)^i
  ‖primeWave X x‖ ≤
    (gaussFront X η x + ‖arcHigh q a (primeCutoff_smooth η) X η ξ F B‖ +
      ‖arcTiny q a X η ξ F B‖) +
    (‖arcChosenSum q a X η ξ F B σ‖ + ‖arcOtherSum q a X η ξ F B σ‖)

theorem SelectedBoxes.on_tile (b : SelectedBoxes B X δ θ ν σ A C)
    (xp : 1 < X) (hp : 0 < η) (hu : η ≤ 1)
    (ha : (q,a) ∈ arcList X) (t : x ∈ scaleTile X (q,a) i) :
    tileComparison q a i X η B σ x := by
  have h : (q:ℝ)*2^i ≤ X^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    exact tile_size ha t
  exact SelectedBoxes.gauss_point b xp hp hu (one_le_pow₀ (by norm_num)) h
    (arcList_iff.mp ha).2.2 x

structure GaussReduction (X G B δ θ ν σ A C : ℝ) : Prop where
  scale : 1 < X
  width : 0 < primeWidth X G ∧ primeWidth X G ≤ 1
  boxes : SelectedBoxes B X δ θ ν σ A C
  front : X * (∫ x in (0:ℝ)..1, gaussFront X (primeWidth X G) x ^ 2) ≤
    4 * log X ^ (-G-10)
  point : ∀ (q a i : ℕ) [NeZero q], (q,a) ∈ arcList X → ∀ x ∈ scaleTile X (q,a) i,
    tileComparison q a i X (primeWidth X G) B σ x

theorem GaussReduction.cover (r : GaussReduction X G B δ θ ν σ A C)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ q a i : ℕ, ∃ _inst : NeZero q, (q,a) ∈ arcList X ∧
      i ∈ range (depth X+1) ∧ x ∈ scaleTile X (q,a) i ∧
      tileComparison q a i X (primeWidth X G) B σ x := by
  obtain ⟨⟨q,a⟩,h,j,m,t⟩ := tile_cover r.scale.le hx
  have p : 1 ≤ q := (arcList_iff.mp h).1.1
  let inst : NeZero q := ⟨by omega⟩
  exact ⟨q,a,j,inst,h,m,t,r.point q a j h x t⟩

/-- Fixed-level arithmetic reduction, with the actual smooth cutoff,
    every assigned arc and the finite selection already instantiated. -/
theorem improvedGauss (g : 0 ≤ G) (bp : 0 ≤ B) (t : θ < 1/2) :
    ∃ ν δ σ A C : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ θ < (ν+θ)/2 ∧
      0 < δ ∧ 0 < σ ∧ 1 ≤ A ∧ 0 ≤ C ∧
      ∀ᶠ X in atTop, GaussReduction X G B δ θ ν σ A C := by
  obtain ⟨ν,δ,σ,A,C,h,n,v,dp,sp,_,ap,cp,b⟩ := improvedSelection bp t
  refine ⟨ν,δ,σ,A,C,h,n,v,dp,sp,ap,cp,?_⟩
  filter_upwards [eventually_gt_atTop 1,primeWidth_bounds g,b,gauss_front_integral g]
    with X xp w z u
  refine ⟨xp,⟨w.1,w.2.1⟩,z,u,?_⟩
  intro q a i inst ha x hx
  exact SelectedBoxes.on_tile z xp w.1 w.2.1 ha hx

end
end GoldbachReview
