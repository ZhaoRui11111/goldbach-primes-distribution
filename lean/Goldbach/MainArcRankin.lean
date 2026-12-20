import MainArcMajorant

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {p m n q l N : ℕ}


def mainArcH (N : ℕ) := ∑' l, mainArcRankin N l

lemma mainArcH_nonneg (N : ℕ) : 0 ≤ mainArcH N :=
  tsum_nonneg (mainArcRankin_nonneg N)

lemma mainArcH_partial (hN : 0 < N) (k : ℕ) :
    (∑ l ∈ range k, mainArcRankin N l) ≤ mainArcConstant 4 * mainArcEnvelope N :=
  (sum_le_sum (fun l _ => mainArcRankin_bound N l)).trans
    ((mainArcSq_bound (mainArcWeight_nonneg N) k).trans
      (mainArcEnvelope_bound hN _ (fun _ hp => (mem_filter.mp hp).2)))

theorem mainArcRankin_sum (hN : 0 < N) : Summable (mainArcRankin N) :=
  summable_of_sum_range_le (mainArcRankin_nonneg N) (mainArcH_partial hN)

theorem mainArcH_bound (hN : 0 < N) :
    mainArcH N ≤ mainArcConstant 4 * mainArcEnvelope N :=
  Real.tsum_le_of_sum_range_le (mainArcRankin_nonneg N) (mainArcH_partial hN)


lemma mainArcCoeff_norm (N q l : ℕ) :
    ‖mainArcCoeff N q l‖ ≤ ‖mainArcCoeff N 1 l‖ := by
  rw [mainArcCoeff_eq,mainArcCoeff_eq N 1,ite_eq_left (Nat.coprime_one_right _)]
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

lemma mainArcCoeff_abs (hN : 0 < N) (q : ℕ) :
    Summable (fun l => ‖mainArcCoeff N q l‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) (mainArcRankin_sum hN)
  by_cases h : l = 0
  · simp [h,mainArcRankin]
  exact (mainArcCoeff_norm N q l).trans (le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)))

lemma mainArcCoeff_tail (hN : 0 < N) (q : ℕ) {T : ℝ} (ht : 0 < T) :
    ‖(∑ l ∈ Icc 1 ⌊T⌋₊, mainArcCoeff N q l) - ∑' l, mainArcCoeff N q l‖ ≤
        mainArcH N / √T := by
  let s := Icc 1 ⌊T⌋₊
  let v := (↑s : Set ℕ)ᶜ
  have hs := mainArcCoeff_abs hN q
  rw [norm_sub_rev,← hs.of_norm.sum_add_tsum_compl (s:=s),add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm (hs.subtype (fun n => n ∈ v))).trans ?_
  rw [le_div_iff₀' (Real.sqrt_pos_of_pos ht),← tsum_mul_left]
  exact Summable.tsum_le_tsum_of_inj (fun i : v => (i:ℕ)) Subtype.val_injective
    (fun i _ => mainArcRankin_nonneg N i) (fun i => by
      by_cases hi : (i:ℕ) = 0
      · simp [hi,mainArcRankin]
      have hu : T < (i:ℕ) := by
        by_contra! h
        exact i.property (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hi,Nat.le_floor h⟩)
      exact mul_le_mul (Real.sqrt_le_sqrt hu.le) (mainArcCoeff_norm _ _ _) (norm_nonneg _)
        (Real.sqrt_nonneg _))
    ((hs.subtype (fun n => n ∈ v)).mul_left _) (mainArcRankin_sum hN)

end GoldbachReview
end
