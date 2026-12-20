import GridShiftTotal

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



variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

variable {σ : ℝ} {f : ℕ}

/-- Uniform bound for one assigned coordinate per reduced fraction.
    The assignment, integer lift and conductor multiple can vary independently. -/
theorem grid_shift_image (xp : 1 ≤ X) (tp : 0 < T) (Qp : 0 < Q) (Qb : Q^2 ≤ X)
    (fp : 0 < f) (sg : σ = 1 ∨ σ = -1)
    (S : Finset (ℕ × ℕ)) (H : ℕ × ℕ → ℝ) {D : ℝ} (dp : 0 ≤ D)
    (h : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      x ∈ minorAway p.1 T (T/(2*X)) ∧
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ X ∧ f ∣ q ∧ ∃ a : ℤ,
        H p ≤ D*((f:ℝ)/q)*((q:ℝ)*(1+X*|x-((a:ℝ)/q-σ*((p.2:ℝ)/p.1))|))⁻¹) :
    (∑ p ∈ S, (tau p.1)⁻¹ * H p) ≤ D*((1+log X)*gridCost X T Q) := by
  have x0 := zero_lt_one.trans_le xp
  have e : ∀ p ∈ S, ∃ (q : ℕ) (a : ℤ), q ∈ (Icc 1 ⌊X⌋₊).filter (fun u => f ∣ u) ∧
      H p ≤ D*((f:ℝ)/q)*((q:ℝ)*(1+X*|x-((a:ℝ)/q-σ*((p.2:ℝ)/p.1))|))⁻¹ := by
    intro p hp
    obtain ⟨_,_,_,_,_,q,l,r,u,a,b⟩ := h p hp
    exact ⟨q,a,mem_filter.mpr ⟨mem_Icc.mpr ⟨l,(Nat.le_floor_iff x0.le).mpr r⟩,u⟩,b⟩
  choose! k a m t using e
  let U := fun q => S.filter (fun p => k p = q)
  let v := fun (q : ℕ) (p : ℕ × ℕ) => (a p:ℝ)/q-σ*((p.2:ℝ)/p.1)
  have b := grid_shift_total (x:=x) xp tp Qp Qb (Nat.floor_le x0.le) fp sg U v (by
    intro q _ _ p hp
    obtain ⟨l,r,w,c,d,_⟩ := h p (mem_filter.mp hp).1
    exact ⟨l,r,w,c,d,a p,rfl⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b dp)
  rw [← sum_fiberwise_of_maps_to m, mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨i,j⟩ := mem_filter.mp hp
  have p0 := grid_tau_pos (h p i).1
  have y := t p i
  rw [j] at y
  refine (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (tau p.1)⁻¹)).trans_eq ?_
  unfold v
  ring

end
end GoldbachReview
