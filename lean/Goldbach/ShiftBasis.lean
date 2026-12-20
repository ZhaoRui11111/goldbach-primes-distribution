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
variable {W η B D : ℝ} {i : ℕ} {z : SourcePoint} {w : ℝ → ℂ}

def unitSource (z u : SourcePoint) : ℂ := if u = z then 1 else 0

lemma basis_tile (hw : ContDiff ℝ ∞ w) (xp : 1 ≤ X) (W : ℝ)
    (m : z ∈ fullWindow X (2^i) B) {q a : ℕ} [NeZero q]
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hq : (q,a) ∈ arcList X) (h : x ∈ scaleTile X (q,a) i) :
    arcOperator hw X W B i (unitSource z) x =
    if z.1.1 ∣ q then arcFactor q a z.1 * arcKernel hw X W z.2 (arcOffsetX X (q,a) x)
    else 0 := by
  have up : (q:ℝ)*2^i ≤ X^(1/2:ℝ) := by rw [← sqrt_eq_rpow]; exact tile_size hq h
  rw [on_tile _ xp _ _ _ _ ⟨hx.1.le,hx.2⟩ hq h,
    branch_eq_window _ _ _ _ _ _ (one_le_pow₀ (by norm_num)) up,arcWindow,sum_filter]
  rw [sum_eq_single_of_mem z m]
  · simp [unitSource]
  · intro u _ ne
    simp [unitSource,ne]

lemma basis_off (hw : ContDiff ℝ ∞ w) (W B : ℝ) (i : ℕ) (b : SourcePoint → ℂ)
    (h : ¬ ∃ p ∈ arcList X, x ∈ scaleTile X p i) :
    arcOperator hw X W B i b x = 0 := by
  exact sum_eq_zero fun p hp => Set.indicator_of_notMem (fun m => h ⟨p,hp,m⟩) _

lemma basis_sum (hw : ContDiff ℝ ∞ w) (xp : 1 ≤ X) (W : ℝ)
    (S : Finset SourcePoint) (hs : S ⊆ fullWindow X (2^i) B) (b : SourcePoint → ℂ)
    (hx : x ∈ shiftDomain) :
    (∑ z ∈ S, b z * arcOperator hw X W B i (unitSource z) x) =
    arcOperator hw X W B i (fun z => if z ∈ S then b z else 0) x := by
  by_cases h : ∃ p ∈ arcList X, x ∈ scaleTile X p i
  · obtain ⟨⟨q,a⟩,hq,tile⟩ := h
    have qp : 0 < q := (arcList_iff.mp hq).1.1
    let inst : NeZero q := ⟨qp.ne'⟩
    have up : (q:ℝ)*2^i ≤ X^(1/2:ℝ) := by rw [← sqrt_eq_rpow]; exact tile_size hq tile
    rw [on_tile _ xp _ _ _ _ ⟨hx.1.le,hx.2⟩ hq tile,
      branch_eq_window _ _ _ _ _ _ (one_le_pow₀ (by norm_num)) up,arcWindow,sum_filter]
    refine Eq.trans ?_ (sum_subset hs ?_)
    · refine sum_congr rfl fun z hz => ?_
      rw [basis_tile hw xp W (hs hz) hx hq tile,ite_eq_left hz]
      split <;> ring
    · intro z _ no
      simp [no]
  · simp only [fun b => basis_off hw W B i b h,mul_zero,sum_const_zero]


end
end GoldbachReview
