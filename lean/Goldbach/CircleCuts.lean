import ArcTiles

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


variable {X x y : ℝ} {p : ArcIndex} {k : ℕ}

def cutHeight (X : ℝ) (p : ArcIndex) (k : ℕ) :=
  if k = 0 then √X / p.1 else (2:ℝ)^(k-1)

def cutPoint (X : ℝ) (p : ArcIndex) (v : ℝ) := (p.2:ℝ)/p.1 + v/X

def circleCuts (X : ℝ) : Finset ℝ :=
  ((arcList X) ×ˢ range (depth X+3)).biUnion fun z =>
    {cutPoint X z.1 (cutHeight X z.1 z.2),cutPoint X z.1 (-cutHeight X z.1 z.2)}

lemma cut_count (xp : 1 < X) : ((circleCuts X).card:ℝ) ≤ 40*X*(1+log X) := by
  unfold circleCuts
  have b (a b : ℝ) : ({a,b} : Finset ℝ).card ≤ 2 :=
    (card_insert_le ..).trans (by simp)
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  refine (Nat.cast_le.mpr (sum_le_sum fun _ _ => b _ _)).trans ?_
  rw [sum_const,smul_eq_mul,card_product,card_range]
  push_cast
  have z := depth_bound xp
  have l := log_pos xp
  have e : (depth X:ℝ) + 3 ≤ 10*(1+log X) := by linarith
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (arc_count xp.le) e (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

lemma cut_mem (xp : 1 < X) (hp : p ∈ arcList X) (hk : k ∈ range (depth X+3))
    (e : |arcOffsetX X p x| = cutHeight X p k) : x ∈ circleCuts X := by
  refine mem_biUnion.mpr ⟨(p,k),mem_product.mpr ⟨hp,hk⟩,?_⟩
  change x ∈ ({cutPoint X p (cutHeight X p k),cutPoint X p (-cutHeight X p k)} : Finset ℝ)
  have h : x = cutPoint X p (arcOffsetX X p x) := by
    unfold cutPoint arcOffsetX
    rw [mul_div_cancel_left₀ _ (by linarith : X ≠ 0)]
    ring
  rcases le_total 0 (arcOffsetX X p x) with a|a
  · rw [abs_of_nonneg a] at e
    exact mem_insert.mpr (.inl (by rwa [← e]))
  · rw [abs_of_nonpos a] at e
    exact mem_insert.mpr (.inr (mem_singleton.mpr (by rwa [← e,neg_neg])))

lemma cut_test (xy : x ≤ y) {f : ℝ → ℝ} (c : Continuous f) {v : ℝ}
    (no : ∀ z ∈ Set.Icc x y, f z ≠ v) :
    (f x ≤ v ↔ f y ≤ v) ∧ (v ≤ f x ↔ v ≤ f y) := by
  have u : ¬ (f x ≤ v ∧ v ≤ f y) := by
    intro h
    obtain ⟨z,m,e⟩ := intermediate_value_Icc xy c.continuousOn h
    exact no z m e
  have w : ¬ (f y ≤ v ∧ v ≤ f x) := by
    intro h
    obtain ⟨z,m,e⟩ := intermediate_value_Icc' xy c.continuousOn h
    exact no z m e
  exact ⟨⟨fun h => (lt_of_not_ge fun a => u ⟨h,a⟩).le,
    fun h => (lt_of_not_ge fun a => w ⟨h,a⟩).le⟩,
    ⟨fun h => (lt_of_not_ge fun a => w ⟨a,h⟩).le,
    fun h => (lt_of_not_ge fun a => u ⟨a,h⟩).le⟩⟩


end
end GoldbachReview
