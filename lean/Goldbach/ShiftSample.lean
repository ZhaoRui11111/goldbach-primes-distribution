import ShiftFactor
import GridShiftImage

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

def basisSquare (X W η B : ℝ) (i : ℕ) (z : SourcePoint) (x : ℝ) :=
  ‖arcOperator (primeCutoff_smooth η) X W B i (unitSource z) x‖^2

lemma basis_sample (xp : 1 < X) (decay : decayAt X W η D)
    (m : z ∈ fullWindow X (2^i) B) (x t s : ℝ) (p : ℕ × ℕ)
    (nz : circleWrap (basisSquare X W η B i z) (x + -turn t s p) ≠ 0) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ X ∧ z.1.1 ∣ q ∧ ∃ a : ℤ,
      circleWrap (basisSquare X W η B i z) (x + -turn t s p) ≤
        basisCost X D η * ((z.1.1:ℝ)/q) *
        ((q:ℝ)*(1+X*|x + -s*t - ((a:ℝ)/q-(-s)*((p.2:ℝ)/p.1))|))⁻¹ := by
  let y := periodPoint (x + -turn t s p)
  have h : ∃ u ∈ arcList X, y ∈ scaleTile X u i := by
    by_contra no
    apply nz
    change basisSquare X W η B i z y = 0
    rw [basisSquare,basis_off _ _ _ _ _ no,norm_zero,zero_pow (by decide)]
  obtain ⟨⟨q,a⟩,hq,g⟩ := h
  have qp : 0 < q := (arcList_iff.mp hq).1.1
  let inst : NeZero q := ⟨qp.ne'⟩
  have qu : (q:ℝ) ≤ X := (arcList_iff.mp hq).1.2.trans
    (by rw [sqrt_eq_rpow]; exact rpow_le_self_of_one_le xp.le (by norm_num))
  have e := basis_tile (primeCutoff_smooth η) xp.le W m (periodPoint_mem _) hq g
  have dvd : z.1.1 ∣ q := by
    by_contra no
    apply nz
    rw [circleWrap,basisSquare,e,ite_eq_right no,norm_zero,zero_pow (by decide)]
  obtain ⟨n,en⟩ := shift_offset X x t s p (q:=q) a
  refine ⟨q,qp,qu,dvd,n,?_⟩
  rw [circleWrap,basisSquare,e,ite_eq_left dvd]
  have b := shift_factor (a:=a) (z:=z) decay qu
    (arcSources_mem.mpr ⟨dvd,(conductor_mem.mp m).2.1⟩) (arcOffsetX X (q,a) y)
  refine b.trans_eq ?_
  unfold y
  rw [en,abs_mul,abs_of_pos (zero_lt_one.trans xp)]

theorem basis_probes (xp : 1 < X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (tp : 0 < T) (u : |t| ≤ T/(2*X)) (decay : decayAt X W η D)
    (m : z ∈ fullWindow X (2^i) B) (x : ℝ) :
    (∑ p ∈ shifts X θ, shiftProbe X T t s (circleWrap (basisSquare X W η B i z)) p x) ≤
      basisCost X D η * ((1+log X)*gridCost X T (X^θ)) := by
  let H := fun p => circleWrap (basisSquare X W η B i z) (x + -turn t s p)
  let S := (shifts X θ).filter (fun p => x + -turn t s p ∈ shiftGate X T t s p ∧ H p ≠ 0)
  have e : (∑ p ∈ shifts X θ, shiftProbe X T t s (circleWrap (basisSquare X W η B i z)) p x) =
      ∑ p ∈ S, (tau p.1)⁻¹ * H p := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    change (if x + -turn t s p ∈ shiftGate X T t s p then (tau p.1)⁻¹ * H p else 0) = _
    by_cases h : H p = 0 <;> simp [h]
  have pos := zero_lt_one.trans xp
  have q : (X^θ)^2 ≤ X := by
    rw [← rpow_mul_natCast pos.le]
    exact rpow_le_self_of_one_le xp.le (by push_cast; linarith)
  rw [e]
  refine grid_shift_image (x:=x + -s*t) (σ:= -s) xp.le tp (by positivity) q
    (conductor_mem.mp m).1.1 (by rcases ss with rfl|rfl <;> norm_num) S H
    (basisCost_nn ..) ?_
  intro p hp
  obtain ⟨h,a,b⟩ := mem_filter.mp hp
  obtain ⟨d,k,c⟩ := shifts_mem.mp h
  obtain ⟨lo,hi⟩ := mem_Icc.mp d
  exact ⟨lo,(Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity)),k,c,
    shift_probe_gate ss u lo a,basis_sample xp decay m x t s p b⟩


end
end GoldbachReview
