import SelectionLoss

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
  {c : Cutoff} {X η F B D A σ θ ν δ K : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}


variable {q : ℕ} [NeZero q] {hc : ContDiff ℝ ∞ c.g}


def remainderCost (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (q J : ℕ) [NeZero q] (X F σ : ℝ) (u : Indices s) :=
  let W := sampleLayer q J s k f hc X u
  let U := quota X s (threshold X u)
  if u ∈ leftKeys s k X (q*F) σ then
    (W.card:ℝ)/U * (radius W^2/(q*F*U)) else 0

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
lemma BoxOutcome.layer_cost (r : BoxOutcome q J s k f hc X (q*F) δ θ ν σ K)
    (x : 0 < X) (u : Indices s) :
    remainderCost s k f hc q J X F σ u ≤
    (∑ z ∈ sampleLayer q J s k f hc X u, ‖boxCoeff s k f c X z‖^2) *
      X^(-(ν+θ)/2) := by
  let W := sampleLayer q J s k f hc X u
  let U := quota X s (threshold X u)
  unfold remainderCost
  dsimp only
  split
  case isFalse => positivity
  rename_i a
  rcases W.eq_empty_or_nonempty with e|ne
  · simp only [show sampleLayer q J s k f hc X u = ∅ from e,
      card_empty,Nat.cast_zero,zero_div,zero_mul,sum_empty,le_refl]
  obtain ⟨p,t,_⟩ := r.layers u ne
  have up : 0 < U := quota_pos x p.vpos
  have l : (W.card:ℝ)/U ≤ ∑ z ∈ W, ‖boxCoeff s k f c X z‖^2 := by
    rw [div_le_iff₀ up,sum_mul]
    have aux (z : Sample q) (hz : z ∈ W) : 1 ≤ ‖boxCoeff s k f c X z‖^2 * U := by
      have b : inBand s k f c (threshold X u) (toSource z) :=
        fun i hi => ⟨p.large i hi z hz,t z hz i hi⟩
      have m := band_lower (z:=toSource z) (k:=k) (f:=f) (c:=c) x p.vpos b
      rw [toSource_coeff] at m
      exact m
    have m := sum_le_sum aux
    rw [sum_const,nsmul_eq_mul,mul_one] at m
    exact m
  exact (mul_le_mul_of_nonneg_left (r.remainder u (mem_filter.mp a).2 ne)
    (div_nonneg (Nat.cast_nonneg _) up.le)).trans
      (mul_le_mul_of_nonneg_right l (by positivity))

theorem BoxOutcome.conductor_cost (r : BoxOutcome q J s k f hc X (q*F) δ θ ν σ K)
    (x : 0 < X) :
    (∑ u ∈ indexSet s (lastLevel X), remainderCost s k f hc q J X F σ u) ≤
    (∑ z ∈ significant q J s k f c X, ‖boxCoeff s k f c X z‖^2) *
      X^(-(ν+θ)/2) := by
  refine (sum_le_sum (fun u _ => r.layer_cost x u)).trans ?_
  rw [← sum_mul,r.sum_split]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

lemma toSource_injective (q : ℕ) : Function.Injective (toSource (q:=q)) := by
  rintro ⟨χ,j⟩ ⟨ψ,k⟩ h
  simp [toSource,ch] at h
  exact Prod.ext (congrArg Additive.ofMul h.1) h.2

lemma mass_slice (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) :
    (∑ z ∈ significant q (windowHeight X F B) s k f c X, ‖boxCoeff s k f c X z‖^2) ≤
    ∑ z ∈ fullWindow X F B with z.1.1 = q, ‖sourceCoeff s k f c X z‖^2 := by
  let S := significant q (windowHeight X F B) s k f c X
  have l : S.image toSource ⊆ (fullWindow X F B).filter (fun z => z.1.1 = q) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨source_mem fp big hz,rfl⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg l (by intros; positivity))
  rw [sum_image (toSource_injective q).injOn]
  exact le_rfl

end
end GoldbachReview
