import FejerCore

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

def fejerPairs (R : ℕ) (j : ℤ) :=
  (fejerIndices R ×ˢ fejerIndices R).filter fun p => (p.1:ℤ) - p.2 = j

def fejerTint (R : ℕ) (j : ℤ) := ((fejerPairs R j).card:ℝ)/R

lemma fejerTint_bound (R : ℕ) (j : ℤ) : 0 ≤ fejerTint R j ∧ fejerTint R j ≤ 1 := by
  have p : (fejerPairs R j).card ≤ (fejerIndices R).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro n hn
      exact (mem_product.mp (mem_filter.mp hn).1).1
    · intro n hn m hm eq
      have a := (mem_filter.mp hn).2
      have b := (mem_filter.mp hm).2
      exact Prod.ext eq (by omega)
  simp only [fejerIndices,Nat.card_Ioc,tsub_zero] at p
  unfold fejerTint
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast p) (by positivity)⟩

theorem fejerCore_expand (R : ℕ) (x : ℝ) :
    (fejerCore R x:ℂ) = ∑ j ∈ FejerFreq R, (fejerTint R j:ℂ) * e (j*x) := by
  let S := fejerIndices R
  let Z := fun p : ℕ × ℕ => (p.1:ℤ)-p.2
  have m : ∀ p ∈ S ×ˢ S, Z p ∈ FejerFreq R := by
    intro p hp
    obtain ⟨u,v⟩ := mem_product.mp hp
    have a := (mem_Ioc.mp u).2
    have b := (mem_Ioc.mp v).2
    rw [FejerFreq,mem_Icc]
    unfold Z
    omega
  have h := harmonic_square S (Nat.cast : ℕ → ℤ) (fun _ => 1) x
  simp only [map_one,one_mul] at h
  unfold fejerCore
  rw [Complex.ofReal_div,h,← sum_product' (f:=fun i k : ℕ => e (((i:ℤ)-k:ℤ)*x)),
    ← sum_fiberwise_of_maps_to m,sum_div]
  refine sum_congr rfl fun j _ => ?_
  have t : (∑ p ∈ fejerPairs R j, e ((Z p:ℝ)*x)) =
      ∑ _p ∈ fejerPairs R j, e (j*x) := by
    refine sum_congr rfl fun p hp => ?_
    rw [show Z p = j from (mem_filter.mp hp).2]
  change (∑ p ∈ fejerPairs R j, e ((Z p:ℝ)*x)) / _ = _
  rw [t,sum_const,nsmul_eq_mul,fejerTint]
  push_cast
  ring

end
end GoldbachReview
