import GaussSmoothing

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

variable {X η : ℝ}

def cutoffEdge (X η : ℝ) :=
  (Icc 1 ⌊2*X⌋₊).filter fun n : ℕ => primeCutoff η (n/X) ≠ 1

lemma cutoffEdge_card (xp : 1 ≤ X) (hp : 0 < η) (hu : η ≤ 1) :
    ((cutoffEdge X η).card:ℝ) ≤ 3*η*X+1 := by
  have p : 0 < X := by linarith
  have u : 0 ≤ (2-η)*X := mul_nonneg (by linarith) p.le
  have low : ⌊(2-η)*X⌋₊ ≤ ⌊2*X⌋₊ := Nat.floor_mono
    (mul_le_mul_of_nonneg_right (by linarith) p.le)
  have sub : cutoffEdge X η ⊆ Ioc 0 ⌊2*η*X⌋₊ ∪ Ioc ⌊(2-η)*X⌋₊ ⌊2*X⌋₊ := by
    intro n hn
    obtain ⟨b,ne⟩ := mem_filter.mp hn
    obtain ⟨a,c⟩ := mem_Icc.mp b
    by_cases l : (n:ℝ) ≤ 2*η*X
    · exact mem_union_left _ (mem_Ioc.mpr ⟨a,Nat.le_floor l⟩)
    · by_cases h : (n:ℝ) ≤ (2-η)*X
      · exact False.elim (ne (primeCutoff_one hp
          ((le_div_iff₀ p).mpr (le_of_not_ge l)) ((div_le_iff₀ p).mpr h)))
      · exact mem_union_right _ (mem_Ioc.mpr ⟨(Nat.floor_lt u).mpr (lt_of_not_ge h),c⟩)
  refine (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le ..))).trans ?_
  rw [Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero,Nat.cast_add,Nat.cast_sub low]
  linarith [Nat.floor_le (by positivity : 0 ≤ 2*η*X),
    Nat.floor_le (by positivity : 0 ≤ 2*X),Nat.lt_floor_add_one ((2-η)*X)]

def cutoffLoss (X η : ℝ) (n : ℕ) := primeLine X n * (1-primeCutoff η (n/X))

theorem cutoff_difference (xp : 1 ≤ X) (hp : 0 < η) (hu : η ≤ 1) (x : ℝ) :
    primeWave X x - smoothMangoldt (primeCutoff η) X x =
      harmonicSum (cutoffEdge X η) (fun n : ℕ => (n:ℤ)) (cutoffLoss X η) x := by
  rw [primeWave_eq,primeCutoff_sum hp hu xp x,← sub_div,← sum_sub_distrib,sum_div,
    harmonicSum,cutoffEdge]
  rw [sum_filter_of_ne (fun n _ h => by
    intro e
    simp [cutoffLoss,e] at h)]
  refine sum_congr rfl fun n _ => ?_
  rw [cutoffLoss,primeLine,Int.cast_natCast]
  ring

lemma cutoffLoss_le (xp : 1 ≤ X) (hp : 0 < η) (hu : η ≤ 1)
    {n : ℕ} (hn : n ∈ cutoffEdge X η) :
    ‖cutoffLoss X η n‖ ≤ log (2*X)/X := by
  have p : 0 < X := by linarith
  obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hn).1
  rw [cutoffLoss,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (primeCutoff_bounds hp hu _).2).trans ?_
  rw [primeLine,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p]
  exact div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
    (log_le_log (by positivity) ((Nat.cast_le.mpr u).trans (Nat.floor_le (by positivity))))) p.le

theorem prime_smoothing_error (xp : 1 ≤ X) (hp : 0 < η) (hu : η ≤ 1) :
    X * (∫ x in (0:ℝ)..1, ‖primeWave X x - smoothMangoldt (primeCutoff η) X x‖^2)
      ≤ (3*η+1/X)*log (2*X)^2 := by
  have p : 0 < X := by linarith
  have h := harmonic_parseval (cutoffEdge X η)
    (freq:=fun n : ℕ => (n:ℤ)) Nat.cast_injective (cutoffLoss X η) 0
  rw [zero_add] at h
  simp_rw [cutoff_difference xp hp hu]
  rw [h]
  calc
    _ ≤ X * ∑ _n ∈ cutoffEdge X η, (log (2*X)/X)^2 := by
      apply mul_le_mul_of_nonneg_left _ p.le
      exact sum_le_sum fun _ hn =>
        pow_le_pow_left₀ (norm_nonneg _) (cutoffLoss_le xp hp hu hn) _
    _ ≤ X * ((3*η*X+1) * (log (2*X)/X)^2) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cutoffEdge_card xp hp hu)
        (sq_nonneg _)) p.le
    _ = _ := by field_simp

theorem prime_arc_point (xp : 1 ≤ X) (hp : 0 < η) (hu : η ≤ 1)
    (x : ℝ) (ha : a.Coprime q) (hq : (q:ℝ) ≤ √X) :
    HasSum (arcMode q a (primeCutoff_smooth η) X η (X*(x-(a:ℝ)/q)))
      (arcModel q a (primeCutoff η) X (X*(x-(a:ℝ)/q))) ∧
    ‖smoothMangoldt (primeCutoff η) X x -
      arcModel q a (primeCutoff η) X (X*(x-(a:ℝ)/q))‖ ≤
        8*(1+log X)^2 * X^(-3/4:ℝ) := by
  have p : 0 < X := by linarith
  refine gauss_expansion (ξ:=X*(x-(a:ℝ)/q)) (primeCutoff_smooth η)
    (primeCutoff_window hp hu) (fun t => (primeCutoff_bounds hp hu t).1) xp hq ha 0 ?_
  rw [mul_div_cancel_left₀ _ p.ne',Int.cast_zero]
  ring

end
end GoldbachReview
