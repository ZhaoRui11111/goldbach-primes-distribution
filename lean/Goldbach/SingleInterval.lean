import ExceptionalRows

/- The one-interval statement of Theorem 1 and Corollary 1.
   The analytic estimate is imported above. Here we identify its discrepancy
   with the supremum over intervals in (0,N), using the residue count itself. -/
set_option autoImplicit false
open Finset Filter Real MeasureTheory
open scoped Classical
noncomputable section
namespace GoldbachReview

/-- The one-interval discrepancy, using the cardinality of admissible classes.
    No choice of X, upper bound function or second interval appears here. -/
def paperDeviations (N q : ℕ) : Set ℝ :=
  {d | ∃ a : ℕ, admissible N q a ∧ ∃ J : Set ℝ, J.OrdConnected ∧
    J ⊆ Set.Ioo 0 (N:ℝ) ∧ d = |repOne N q a J -
      singular N / (((range q).filter (admissible N q)).card : ℝ) * volume.real J|}

/-- The discrepancy D(N,q) of the paper, independent of the averaging scale. -/
def paperD (N q : ℕ) := sSup (paperDeviations N q)

theorem single_interval_lub {X : ℝ} {N q : ℕ}
    (ev : Even N) (qp : 0 < q) (nx : (N:ℝ) ≤ 2*X) :
    IsLUB (paperDeviations N q) (maxDeviation X N q) := by
  have bound (d : ℝ) : maxDeviation X N q ≤ d ↔ oneErrors X N q d :=
    (maxDeviation_iff ev qp).trans (intervals_iff nx)
  unfold paperDeviations
  rw [row_admissible_card N q ev qp]
  constructor
  · rintro _ ⟨a,ha,J,hJ,sub,rfl⟩
    exact (bound _).mp le_rfl a ha J hJ sub
  · intro d hd
    exact (bound d).mpr fun a ha J hJ sub => hd ⟨a,ha,J,hJ,sub,rfl⟩

theorem paperD_eq {X : ℝ} {N q : ℕ}
    (ev : Even N) (qp : 0 < q) (nx : (N:ℝ) ≤ 2*X) :
    paperD N q = maxDeviation X N q := by
  have ne : (paperDeviations N q).Nonempty := by
    obtain ⟨a, ha⟩ := row_admissible_exists N q ev qp
    exact ⟨_,a,ha,∅,Set.ordConnected_empty,Set.empty_subset _,rfl⟩
  have lub := single_interval_lub ev qp nx
  exact (isLUB_csSup ne ⟨_,lub.1⟩).unique lub

/-- Sum over moduli before taking the square. -/
def paperRow (X θ b : ℝ) (N : ℕ) :=
  ∑ q ∈ Icc 1 ⌊X^θ⌋₊, (q.divisors.card : ℝ)^b * paperD N q

theorem paperRow_eq {X θ b : ℝ} {N : ℕ} (hx : 1 < X) (hn : N ∈ rows X) :
    paperRow X θ b N = rowError X θ b (maxDeviation X) N := by
  refine sum_congr rfl fun q hq => ?_
  rw [paperD_eq (mem_filter.mp hn).2 (mem_Icc.mp hq).1 (row_upper hx hn)]

/-- Theorem 1, with one interval and the cardinality of the admissible classes. -/
theorem single_main {θ A b : ℝ} (tp : 0 < θ) (th : θ < 1/2)
    (ap : 0 < A) (bp : 0 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      √((∑ N ∈ (Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even, paperRow X θ b N ^ 2) / X) ≤
        K * X / log X ^ A := by
  obtain ⟨K, hk, h⟩ := manuscript_one tp th ap bp
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with X hh
  have eqn : (∑ N ∈ rows X, paperRow X θ b N ^ 2) =
      ∑ N ∈ rows X, rowError X θ b (maxDeviation X) N ^ 2 :=
    sum_congr rfl fun _ hn => congrArg (fun t : ℝ => t ^ 2) (paperRow_eq hh.1 hn)
  refine ⟨hh.1,?_⟩
  change √((∑ N ∈ rows X, paperRow X θ b N ^ 2) / X) ≤ _
  rw [eqn]
  exact hh.2

/-- Corollary 1 for that same weighted sum. -/
theorem single_exceptional {θ b B C : ℝ} (tp : 0 < θ) (th : θ < 1/2)
    (bp : 0 ≤ b) (hp : 0 < B) (cp : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
      ((((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter Even).filter fun N =>
        X / log X ^ B < paperRow X θ b N).card : ℝ) ≤ K * X / log X ^ C := by
  obtain ⟨K,hk,h⟩ := exceptional_rows tp th bp hp cp
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with X hh
  have eqn : ((rows X).filter fun N => X / log X ^ B < paperRow X θ b N) =
      exceptionalRows X θ b B := by
    refine filter_congr fun n hn => ?_
    rw [paperRow_eq hh.1 hn]
  refine ⟨hh.1,?_⟩
  change (((rows X).filter fun N => X / log X ^ B < paperRow X θ b N).card : ℝ) ≤ _
  rw [eqn]
  exact hh.2

end GoldbachReview
end
