import DistributionTheorem
import RowSemantics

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


open scoped ArithmeticFunction.vonMangoldt
variable {X A b θ P B D : ℝ} {N q a R n : ℕ} {I : Set ℝ}

/-- The absolute deviations, for fixed N, q and a, as the two intervals vary. -/
def intervalDeviations (X : ℝ) (N q a : ℕ) : Set ℝ :=
  {d | ∃ I J, Window X I ∧ Window X J ∧
    d = |repTwo N q a I J - predicted N q (overlap N I J)|}

def intervalSup (X : ℝ) (N q a : ℕ) := sSup (intervalDeviations X N q a)

lemma intervalDeviations_nonempty (X : ℝ) (N q a : ℕ) :
    (intervalDeviations X N q a).Nonempty := by
  have h : Window X ∅ := ⟨Set.ordConnected_empty,Set.empty_subset _⟩
  exact ⟨_,∅,∅,h,h,rfl⟩

/-- The real supremum is a genuine least upper bound, even at finite X.
    This proof of boundedness does not use the distribution estimate. -/
lemma intervalDeviations_bounded (X : ℝ) (N q a : ℕ) :
    BddAbove (intervalDeviations X N q a) := by
  refine ⟨(∑ n ∈ Icc 1 N, |primeWeight N n|) +
    |singular N / admissibleCount N q| * volume.real (Set.Ioo 0 (N:ℝ)), ?_⟩
  rintro d ⟨I,J,u,v,rfl⟩
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · unfold repTwo
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    split
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  · rw [predicted,abs_mul,abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (overlap_range u v).2
      (measure_Ioo_lt_top.ne)) (abs_nonneg _)

theorem intervalSup_lub (X : ℝ) (N q a : ℕ) :
    IsLUB (intervalDeviations X N q a) (intervalSup X N q a) :=
  isLUB_csSup (intervalDeviations_nonempty ..) (intervalDeviations_bounded ..)

def rowResidues (N q : ℕ) := (range q).filter (admissible N q)

lemma rowResidues_mem : a ∈ rowResidues N q ↔ admissible N q a :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr h.1,h⟩⟩

lemma rowResidues_nonempty (ev : Even N) (qp : 0 < q) :
    (rowResidues N q).Nonempty := by
  obtain ⟨a,h⟩ := row_admissible_exists N q ev qp
  exact ⟨a,rowResidues_mem.mpr h⟩

def maxDeviation (X : ℝ) (N q : ℕ) :=
  if h : (rowResidues N q).Nonempty then (rowResidues N q).sup' h (intervalSup X N q) else 0

theorem maxDeviation_attained (X : ℝ) (ev : Even N) (qp : 0 < q) :
    ∃ a, admissible N q a ∧ maxDeviation X N q = intervalSup X N q a := by
  have h := rowResidues_nonempty ev qp
  rw [maxDeviation,dite_eq_left h]
  obtain ⟨a,ha,m⟩ := exists_mem_eq_sup' h (intervalSup X N q)
  exact ⟨a,rowResidues_mem.mp ha,m⟩

theorem maxDeviation_iff (ev : Even N) (qp : 0 < q) {d : ℝ} :
    maxDeviation X N q ≤ d ↔ twoErrors X N q d := by
  have h := rowResidues_nonempty ev qp
  rw [maxDeviation,dite_eq_left h]
  constructor
  · intro m a ha I J u v
    exact ((intervalSup_lub X N q a).1 ⟨I,J,u,v,rfl⟩).trans
      ((le_sup' (intervalSup X N q) (rowResidues_mem.mpr ha)).trans m)
  · intro m
    refine sup'_le h _ fun a ha => (intervalSup_lub X N q a).2 ?_
    rintro d ⟨I,J,u,v,rfl⟩
    exact m a (rowResidues_mem.mp ha) I J u v

lemma maxDeviation_nonneg (X : ℝ) (ev : Even N) (qp : 0 < q) :
    0 ≤ maxDeviation X N q := by
  have m := (maxDeviation_iff (X:=X) ev qp).mp le_rfl
  obtain ⟨a,ha⟩ := row_admissible_exists N q ev qp
  have h : Window X ∅ := ⟨Set.ordConnected_empty,Set.empty_subset _⟩
  exact (abs_nonneg _).trans (m a ha ∅ ∅ h h)

end
end GoldbachReview
