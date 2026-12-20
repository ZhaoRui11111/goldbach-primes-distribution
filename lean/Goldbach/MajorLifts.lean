import MajorCost
import UnitLifts

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.PrimeDistribution

variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

variable {m : ℕ} [NeZero q] [NeZero m]


def majorLifts (d : q ∣ m) (a : ℕ) : Finset (ZMod m) :=
  univ.filter fun r => ZMod.castHom d (ZMod q) r = (a:ZMod q)

omit [NeZero q] in
lemma major_lift_test (d : q ∣ m) (a : ℕ) (r : ZMod m) :
    r ∈ majorLifts d a ↔ ZMod.castHom d (ZMod q) r = (a:ZMod q) := by
  simp only [majorLifts,mem_filter,mem_univ,true_and]

omit [NeZero q] in
lemma major_unit_image (d : q ∣ m) (ha : a.Coprime q) :
    ((majorLifts d a).filter fun r => r.val.Coprime m) =
      (unitFibre d (ZMod.unitOfCoprime a ha)).image (fun r : (ZMod m)ˣ => (r:ZMod m)) := by
  ext r
  constructor
  · intro h
    obtain ⟨t,hp⟩ := mem_filter.mp h
    refine mem_image.mpr ⟨ZMod.unitOfCoprime r.val hp,?_,by simp⟩
    refine mem_filter.mpr ⟨mem_univ _,Units.ext ?_⟩
    rw [ZMod.unitsMap_val,ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val,ZMod.coe_unitOfCoprime]
    exact (major_lift_test d a r).mp t
  · intro h
    obtain ⟨u,t,rfl⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨(major_lift_test d a _).mpr ?_,?_⟩
    · rw [ZMod.castHom_apply,← ZMod.unitsMap_val d,(mem_filter.mp t).2,ZMod.coe_unitOfCoprime]
    · rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
      exact u.isUnit

theorem major_partner_mass (d : q ∣ m) (a N : ℕ) (x : ℝ) :
    (∑ r ∈ majorLifts d a, psiAP x m ((N:ZMod m)-r).val) =
      psiAP x q ((N:ZMod q)-a).val := by
  simp only [psiAP,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have e (r : ZMod m) :
      n ≡ ((N:ZMod m)-r).val [MOD m] ↔ (N:ZMod m) - n = r := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    constructor <;> intro h <;> linear_combination -h
  have u : (N:ZMod m)-n ∈ majorLifts d a ↔ n ≡ ((N:ZMod q)-a).val [MOD q] := by
    rw [major_lift_test,map_sub,map_natCast,map_natCast,← ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_zmod_val]
    constructor <;> intro h <;> linear_combination -h
  simp only [e]
  rw [sum_ite_eq]
  simp only [u]

end GoldbachReview
end
