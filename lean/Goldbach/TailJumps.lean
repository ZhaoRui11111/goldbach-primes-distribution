import MinorTarget
import StableTiles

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



variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}


def tailStep (h z : ℝ) : ℝ → ℝ :=
  (Set.Icc (z-h) z).indicator (fun _ => (1:ℝ))

def tailVisits (S : Finset ℝ) (h x : ℝ) := ∑ z ∈ S, tailStep h z x

lemma tail_step_nn (h z x : ℝ) : 0 ≤ tailStep h z x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma tail_step_integral (hp : 0 ≤ h) (z : ℝ) :
    Integrable (tailStep h z) ∧ (∫ x, tailStep h z x) = h := by
  unfold tailStep
  refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne),?_⟩
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    sub_sub_cancel,max_eq_left hp,smul_eq_mul,mul_one]

lemma tail_visits_integral (S : Finset ℝ) (hp : 0 ≤ h) :
    IntegrableOn (tailVisits S h) shiftDomain ∧
      (∫ x in shiftDomain, tailVisits S h x) ≤ S.card * h := by
  have i : Integrable (tailVisits S h) :=
    integrable_finsetSum _ (fun z _ => (tail_step_integral hp z).1)
  refine ⟨i.integrableOn,(setIntegral_le_integral i
    (Eventually.of_forall fun x => sum_nonneg fun _ _ => tail_step_nn ..)).trans_eq ?_⟩
  unfold tailVisits
  rw [integral_finsetSum _ (fun z _ => (tail_step_integral hp z).1)]
  simp only [fun z => (tail_step_integral hp z).2,sum_const,nsmul_eq_mul]

/-- A segment avoiding all cuts, including the period endpoint, stays inside
    the same assignment. The exceptional segments are charged individually. -/
lemma tail_jump (S : Finset ℝ) (lp : 0 ≤ L) (mp : 0 ≤ M)
    (bounded : ∀ x, 0 ≤ U x ∧ U x ≤ M)
    (lip : ∀ x ∈ shiftDomain, ∀ y ∈ shiftDomain, x ≤ y →
      (∀ z ∈ Set.Icc x y, z ∉ S) → |U x - U y| ≤ L*(y-x))
    (hp : 0 ≤ h) (hx : x ∈ shiftDomain) :
    |U x - U (x+h)| ≤ L*h + M*tailVisits (insert 1 S) h x := by
  by_cases hit : ∃ z ∈ insert (1:ℝ) S, z ∈ Set.Icc x (x+h)
  · obtain ⟨z,hz,l,r⟩ := hit
    have c : 1 ≤ tailVisits (insert 1 S) h x := by
      refine le_trans ?_ (single_le_sum (f:=fun a => tailStep h a x)
        (fun _ _ => tail_step_nn ..) hz)
      rw [tailStep,Set.indicator_of_mem (show x ∈ Set.Icc (z-h) z from
        ⟨by linarith,l⟩)]
    refine le_trans ?_ (le_add_of_nonneg_of_le (mul_nonneg lp hp)
      (le_mul_of_one_le_right mp c))
    exact abs_sub_le_iff.mpr ⟨sub_le_self _ (bounded _).1 |>.trans (bounded _).2,
      sub_le_self _ (bounded _).1 |>.trans (bounded _).2⟩
  have hy : x+h ∈ shiftDomain :=
    ⟨add_pos_of_pos_of_nonneg hx.1 hp,le_of_not_gt fun z =>
      hit ⟨1,mem_insert_self ..,hx.2,z.le⟩⟩
  have b := lip x hx (x+h) hy (le_add_of_nonneg_right hp)
    (fun z hz m => hit ⟨z,mem_insert_of_mem m,hz⟩)
  rw [add_sub_cancel_left] at b
  exact b.trans (le_add_of_nonneg_right (mul_nonneg mp
    (sum_nonneg fun _ _ => tail_step_nn ..)))

end
end GoldbachReview
