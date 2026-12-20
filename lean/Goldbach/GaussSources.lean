import WindowSplit
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.DirichletLFunctions.GaussSums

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

/-- There is one source per character at level q, including level one. -/
def arcSources (q : ℕ) : Finset Source :=
  q.divisors.sigma fun f => (univ : Finset (DirichletCharacter ℂ f)).filter
    (fun χ => χ.IsPrimitive)

def arcChar (q : ℕ) (s : Source) : DirichletCharacter ℂ q :=
  if h : s.1 ∣ q then raised s h else 1

def arcFactor (q a : ℕ) [NeZero q] (s : Source) : ℂ :=
  arcChar q s a * shiftedGaussSum (arcChar q s)⁻¹ 1 / (q.totient:ℂ)

lemma arcSources_mem : s ∈ arcSources q ↔ s.1 ∣ q ∧ s.2.IsPrimitive := by
  simp [arcSources,Nat.mem_divisors,NeZero.ne q]

omit [NeZero q] in
lemma arcChar_eq (hs : s.1 ∣ q) : arcChar q s = raised s hs := dite_eq_left hs

theorem arcChar_inj (q : ℕ) [NeZero q] :
    Set.InjOn (arcChar q) (arcSources q : Set Source) := by
  intro x hx y hy h
  obtain ⟨dx,px⟩ := arcSources_mem.mp hx
  obtain ⟨dy,py⟩ := arcSources_mem.mp hy
  rw [arcChar_eq dx,arcChar_eq dy] at h
  exact primitive_unique px py dx dy h

theorem arcChar_surj (χ : DirichletCharacter ℂ q) :
    ∃ s ∈ arcSources q, arcChar q s = χ := by
  let u : Source := ⟨χ.conductor,χ.primitiveCharacter⟩
  have d : u.1 ∣ q := χ.conductor_dvd_level
  refine ⟨u,arcSources_mem.mpr ⟨d,χ.primitiveCharacter_isPrimitive⟩,?_⟩
  rw [arcChar_eq d]
  exact χ.changeLevel_primitiveCharacter

theorem sum_arcSources {A : Type*} [AddCommMonoid A] (g : DirichletCharacter ℂ q → A) :
    (∑ s ∈ arcSources q, g (arcChar q s)) = ∑ χ, g χ :=
  sum_bij (fun s _ => arcChar q s) (fun _ _ => mem_univ _)
    (fun _ hx _ hy h => arcChar_inj q hx hy h)
    (fun χ _ => by obtain ⟨u,d,h⟩ := arcChar_surj χ; exact ⟨u,d,h⟩) (fun _ _ => rfl)

theorem card_arcSources (q : ℕ) [NeZero q] : (arcSources q).card = q.totient := by
  have h := sum_arcSources (q:=q) (fun _ => (1:ℕ))
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using h

lemma arcChar_conductor (hs : s ∈ arcSources q) : (arcChar q s).conductor = s.1 := by
  obtain ⟨d,p⟩ := arcSources_mem.mp hs
  rw [arcChar_eq d,raised,DirichletCharacter.conductor_changeLevel]
  exact p

lemma arcGauss_bound (hs : s ∈ arcSources q) :
    ‖shiftedGaussSum (arcChar q s)⁻¹ 1‖ ≤ √(s.1:ℝ) := by
  rw [norm_gaussSum_one_eq,DirichletCharacter.conductor_inv,arcChar_conductor hs]
  split
  · exact le_rfl
  · exact sqrt_nonneg _

theorem arcFactor_bound (hs : s ∈ arcSources q) (a : ℕ) :
    ‖arcFactor q a s‖ ≤ √(s.1:ℝ)/(q.totient:ℝ) := by
  rw [arcFactor,norm_div,norm_mul,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (mul_le_of_le_one_left (norm_nonneg _) ((arcChar q s).norm_le_one _)).trans
    (arcGauss_bound hs)

end
end GoldbachReview
