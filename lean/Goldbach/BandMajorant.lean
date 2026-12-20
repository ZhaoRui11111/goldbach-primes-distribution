import BandHit

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter
variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

variable {y G t x : ℝ} {i : ℕ}

def bandStage (X η B σ : ℝ) (i : ℕ) (x : ℝ) :=
  if i=0 then bandSweep X η 1 B σ 1 (-2) 2 x
  else bandSweep X η (2^i) B σ (2^i) 1 2 x + bandSweep X η (2^i) B σ (-(2^i)) 1 2 x

lemma band_stage_nn (X η B σ : ℝ) (i : ℕ) (x : ℝ) : 0 ≤ bandStage X η B σ i x := by
  unfold bandStage
  split
  · exact band_sweep_nn ..
  · exact add_nonneg (band_sweep_nn ..) (band_sweep_nn ..)

lemma band_major (xp : 1 < X) (G B σ : ℝ) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    circleOther X G B σ x ^ 4 ≤ ∑ i ∈ range (depth X+1), bandStage X (primeWidth X G) B σ i x := by
  have h : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  obtain ⟨⟨q,a⟩,m,i,hi,t⟩ := tile_cover xp.le h
  obtain ⟨⟨p,_⟩,l,_⟩ := arcList_iff.mp m
  let inst : NeZero q := ⟨Nat.ne_of_gt p⟩
  have u : q ≤ maxSource X (2^i) := by
    unfold maxSource
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity),← sqrt_eq_rpow]
    exact tile_size m t
  refine le_trans ?_ (single_le_sum (f:=fun i => bandStage X (primeWidth X G) B σ i x)
    (fun _ _ => band_stage_nn ..) hi)
  rw [circleOther,circlePart_on _ xp h m t,bandStage]
  obtain ⟨e,d⟩ := tile_bounds t
  by_cases b : i = 0
  · subst i
    rw [ite_eq_left rfl,pow_zero]
    rw [pow_zero] at u e
    exact band_hit one_ne_zero l u (by rw [div_one]; exact _root_.abs_le.mp (by linarith))
  rw [ite_eq_right b]
  have fp : 0 < (2:ℝ)^i := by positivity
  have y := d b
  rcases le_total 0 (arcOffsetX X (q,a) x) with pos|neg
  · rw [abs_of_nonneg pos] at e y
    refine (band_hit fp.ne' l u ?_).trans (le_add_of_nonneg_right (band_sweep_nn ..))
    exact ⟨(le_div_iff₀ fp).mpr (by linarith),(div_le_iff₀ fp).mpr e.le⟩
  · rw [abs_of_nonpos neg] at e y
    refine (band_hit (neg_ne_zero.mpr fp.ne') l u ?_).trans (le_add_of_nonneg_left (band_sweep_nn ..))
    rw [div_neg,← neg_div]
    exact ⟨(le_div_iff₀ fp).mpr (by linarith),(div_le_iff₀ fp).mpr e.le⟩

end
end GoldbachReview
