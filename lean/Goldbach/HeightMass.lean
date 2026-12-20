import SingleHeight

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

variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}
variable {i : ℕ} {j : ℤ} {η D x : ℝ}

def arcSlab (X F : ℝ) (q a : ℕ) :=
  Set.Icc ((a:ℝ)/q-2*F/X) ((a:ℝ)/q+2*F/X)

lemma tile_slab (xp : 0 < X) {p : ArcIndex} (h : x ∈ scaleTile X p i) :
    x ∈ arcSlab X (2^i) p.1 p.2 := by
  have u := (tile_bounds h).1
  rw [arcOffsetX,abs_mul,abs_of_pos xp,mul_comm,← lt_div_iff₀ xp] at u
  obtain ⟨a,b⟩ := _root_.abs_lt.mp u
  exact ⟨by linarith,by linarith⟩

def rayCharge (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) (q a : ℕ) :=
  (arcSlab X F q a).indicator fun _ => ‖ray q a b j‖^2

lemma rayCharge_nn (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) (q a : ℕ) (x : ℝ) :
    0 ≤ rayCharge X F b j q a x := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

lemma rayCharge_int (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) (q a : ℕ) :
    Integrable (rayCharge X F b j q a) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)

lemma rayCharge_area (xp : 0 < X) (fp : 1 ≤ F) (b : SourcePoint → ℂ)
    (j : ℤ) (q a : ℕ) :
    X * (∫ x, rayCharge X F b j q a x) = 4*F*‖ray q a b j‖^2 := by
  have p : 0 < F := by linarith
  unfold rayCharge arcSlab
  rw [integral_indicator measurableSet_Icc,setIntegral_const,volume_real_Icc,smul_eq_mul,
    show (a:ℝ)/q+2*F/X-((a:ℝ)/q-2*F/X) = 4*F/X by ring,max_eq_left (by positivity)]
  field_simp

def allCharges (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) (x : ℝ) :=
  ∑ q ∈ Icc 1 (maxSource X F), ∑ a ∈ Icc 0 q, rayCharge X F b j q a x

lemma allCharges_nn (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) (x : ℝ) :
    0 ≤ allCharges X F b j x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => rayCharge_nn _ _ _ _ _ _ _

lemma allCharges_int (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) :
    Integrable (allCharges X F b j) :=
  integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => rayCharge_int X F b j q a

lemma allCharges_area (x : 1 < X) (fp : 1 ≤ F) (b : SourcePoint → ℂ) (j : ℤ) :
    X * (∫ y, allCharges X F b j y) ≤ 4*F*(12*(1+log X)^2 *
      ∑ s ∈ fixedSources (maxSource X F), ‖b (s,j)‖^2) := by
  have xp : 0 < X := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ray_total x fp j b) (by linarith : 0 ≤ 4*F))
  unfold allCharges
  rw [integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun a _ =>
    rayCharge_int X F b j q a),mul_sum,mul_sum]
  refine le_of_eq (sum_congr rfl fun q _ => ?_)
  rw [integral_finsetSum _ (fun a _ => rayCharge_int X F b j q a),mul_sum,mul_sum]
  exact sum_congr rfl fun a _ => rayCharge_area xp fp b j q a

lemma ray_value (hw : ContDiff ℝ ∞ w) (xp : 1 < X) (W : ℝ) (b : SourcePoint → ℂ)
    (j : ℤ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    {p : ArcIndex} (hp : p ∈ arcList X) (t : x ∈ scaleTile X p i) :
    rayPiece hw X W i b j x = ray p.1 p.2 b j * arcKernel hw X W j (arcOffsetX X p x) := by
  unfold rayPiece
  rw [sum_eq_single_of_mem _ hp,Set.indicator_of_mem t]
  exact fun z hz ne => Set.indicator_of_notMem
    (fun m => ne (tile_unique xp.le hx hp t hz m).1) _

lemma ray_major (hw : ContDiff ℝ ∞ w) (xp : 1 < X) (b : SourcePoint → ℂ) (j : ℤ)
    (hc : ∀ t, |t| ≤ 2*2^i → ‖arcKernel hw X W j t‖ ≤ D)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖rayPiece hw X W i b j x‖^2 ≤ D^2 * allCharges X (2^i) b j x := by
  rcases em (∃ p ∈ arcList X, x ∈ scaleTile X p i) with ⟨p,hp,t⟩|h
  · rw [ray_value hw xp _ _ _ hx hp t,norm_mul,mul_pow,mul_comm]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc _ (tile_bounds t).1.le) _)
      ?_ (sq_nonneg _) (sq_nonneg _)
    have m := arcList_iff.mp hp
    have u := tile_size hp t
    rw [sqrt_eq_rpow] at u
    have r : p.1 ∈ Icc 1 (maxSource X (2^i)) :=
      mem_Icc.mpr ⟨m.1.1,Nat.le_floor ((le_div_iff₀ (by positivity)).mpr u)⟩
    have e : ‖ray p.1 p.2 b j‖^2 = rayCharge X (2^i) b j p.1 p.2 x :=
      (Set.indicator_of_mem (tile_slab (by linarith : 0 < X) t) (fun _ => ‖ray p.1 p.2 b j‖^2)).symm
    refine e.le.trans ?_
    unfold allCharges
    refine le_trans ?_ (single_le_sum (f:=fun q => ∑ a ∈ Icc 0 q, rayCharge X (2^i) b j q a x)
      (fun _ _ => sum_nonneg fun _ _ => rayCharge_nn _ _ _ _ _ _ _) r)
    exact single_le_sum (f:=fun a => rayCharge X (2^i) b j p.1 a x)
      (fun _ _ => rayCharge_nn _ _ _ _ _ _ _) (mem_Icc.mpr ⟨Nat.zero_le _,m.2.1⟩)
  · push Not at h
    have z : rayPiece hw X W i b j x = 0 :=
      sum_eq_zero fun p hp => Set.indicator_of_notMem (h p hp) _
    rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (allCharges_nn _ _ _ _ _)

end
end GoldbachReview
