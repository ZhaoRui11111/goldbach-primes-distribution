import MainArcRowWeight

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

open LixiangAnalyticNumberTheory.AdditiveNumberTheory


lemma mainArcRowError (x1 : 1 ≤ X) (lg : 1 ≤ log X) (th : θ < 1/2)
    (power : (mainArcExponent b:ℝ) + (A+2) ≤ P/2)
    (budget : (∑ q ∈ moduli X θ, tau q^b * majorReplacementBound X (log X^P) q) ≤
       X/log X^(A+2)) (N : ℕ) :
    rowError X θ b (mainArcCost X (log X^P)) N ≤ mainArcRowWeight b N * (X/log X^(A+2)) := by
  have xp : 0 < X := by linarith
  have h := mainArcH_nonneg N
  calc
    _ = (∑ q ∈ moduli X θ, tau q^b * majorReplacementBound X (log X^P) q) +
        (∑ q ∈ moduli X θ, tau q^b * ((q:ℝ)/(q.totient:ℝ)^2)) *
          (mainArcH N * (6*X/√(log X^P))) := by
      rw [rowError,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun q _ => by unfold mainArcCost mainArcScale tau; ring
    _ ≤ _ := by
      rw [mainArcRowWeight,add_mul,one_mul]
      exact add_le_add budget ((mul_le_mul_of_nonneg_right (mainArcModulus_sum x1 lg th b)
        (by positivity)).trans (mainArcSaving xp lg power N))

/-- The full weighted row estimate for the sum of the major center integrals.
    It holds before selecting a residue class in any individual row. -/
theorem mainArcRows (tp : 0 ≤ θ) (th : θ < 1/2) (bp : 0 ≤ b) (ap : 0 ≤ A)
    (power : (mainArcExponent b:ℝ) + (A+2) ≤ P/2) :
    ∀ᶠ X : ℝ in atTop, let T := log X^P; ∀ t : ℝ, |t| ≤ T/(2*X) →
      rowEstimate (mainArcErrors T t) X θ b (mainArcRowConstant b * X/log X^(A+2)) := by
  have pp : 0 ≤ P := by linarith [Nat.cast_nonneg (α:=ℝ) (mainArcExponent b)]
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    major_replacement tp th pp bp (by positivity : 0 ≤ A+2)] with X x1 lg major
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have ht : 1 ≤ log X^P := Real.one_le_rpow lg pp
  have hc (N : ℕ) (q : ℕ) (hq : q ∈ moduli X θ) : 0 ≤ mainArcCost X (log X^P) N q :=
    add_nonneg (major.1 q hq).1 (mul_nonneg (mainArcScale_nonneg _ _) (by positivity))
  intro T t hu
  refine ⟨mainArcCost X T, fun N hn q hq => ⟨hc N q hq,mainArcCost_bound x1 ht hu hn
    (mem_Icc.mp hq).1 ((mainArcModulus_limit x1.le th hq).trans (by linarith))⟩,?_⟩
  have hp (N : ℕ) : 0 ≤ rowError X θ b (mainArcCost X T) N :=
    sum_nonneg fun q hq => mul_nonneg (by positivity) (hc N q hq)
  refine (sum_le_sum fun n _ => pow_le_pow_left₀ (hp n)
    (mainArcRowError x1.le lg th power major.2 n) 2).trans ?_
  simp only [mul_pow,← sum_mul]
  refine (mul_le_mul_of_nonneg_right (mainArcRowWeight_moment xp b)
    (sq_nonneg (X/log X^(A+2)))).trans_eq ?_
  ring

end GoldbachReview
end
