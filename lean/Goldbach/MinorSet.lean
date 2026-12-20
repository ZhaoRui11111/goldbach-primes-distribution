import CircleShift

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


variable {q d : ℕ} {X T r x t : ℝ}

/-- All integer translates are included by ranging over all signed numerators. -/
def minorAway (d : ℕ) (T r : ℝ) :=
  {x : ℝ | ∀ l : ℕ, 1 ≤ l → (l:ℝ) ≤ T → ∀ h : ℤ,
      r < |x - (h:ℝ)/(d*l)|}

def minorSet (X T : ℝ) (d : ℕ) := minorAway d T (T/X)

lemma minor_measurable (d : ℕ) (T r : ℝ) : MeasurableSet (minorAway d T r) := by
  simp only [minorAway,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (by fun_prop)

lemma minor_mono (qp : 0 < q) (dvd : d ∣ q) :
    minorAway q T r ⊆ minorAway d T r := by
  obtain ⟨k,rfl⟩ := dvd
  have dk := Nat.pos_of_mul_pos_right qp
  have dd := Nat.pos_of_mul_pos_left qp
  intro y hy l hl lt' h
  have eq : (h:ℝ)/(d*l) = ((h*k:ℤ):ℝ)/(((d*k:ℕ):ℝ)*l) := by
    push_cast
    field_simp
  rw [eq]
  exact hy l hl lt' _

lemma minor_add (p : 0 < d) (hx : x ∈ minorAway d T r) (a : ℤ) :
    x + (a:ℝ)/d ∈ minorAway d T r := by
  intro l hl lt' h
  have eq : x + (a:ℝ)/d - (h:ℝ)/(d*l) = x - ((h-a*l:ℤ):ℝ)/(d*l) := by
    push_cast
    field_simp
    ring
  rw [eq]
  exact hx l hl lt' _

lemma minor_add_iff (p : 0 < d) (a : ℤ) :
    x + (a:ℝ)/d ∈ minorAway d T r ↔ x ∈ minorAway d T r := by
  refine ⟨fun h => ?_, fun h => minor_add p h a⟩
  simpa only [Int.cast_neg,neg_div,add_neg_cancel_right] using minor_add p h (-a)

lemma minor_half (hx : x ∈ minorSet X T d) (u : |t| ≤ T/(2*X)) :
    x+t ∈ minorAway d T (T/(2*X)) := by
  intro l hl lt' h
  have a := hx l hl lt' h
  have m : T/X = 2*(T/(2*X)) := by ring
  rw [m] at a
  have b := abs_sub (x+t-(h:ℝ)/(d*l)) t
  rw [show x+t-(h:ℝ)/(d*l)-t = x-(h:ℝ)/(d*l) by ring] at b
  linarith

/-- Moving the selected coordinate to the left or right gives the same
    exclusion radius. The first entry holds before shifting the original wave,
    the second at y−t when y=x+a/d+t. -/
theorem minor_both (p : 0 < d) (hx : x ∈ minorSet X T d) (u : |t| ≤ T/(2*X))
    (a : ℤ) :
    x+t ∈ minorAway d T (T/(2*X)) ∧
      (x+(a:ℝ)/d+t)-t ∈ minorAway d T (T/(2*X)) := by
  rw [add_sub_cancel_right,minor_add_iff p]
  refine ⟨minor_half hx u,?_⟩
  simpa using minor_half hx (show |(0:ℝ)| ≤ T/(2*X) by rw [abs_zero]; exact (abs_nonneg _).trans u)


end
end GoldbachReview
