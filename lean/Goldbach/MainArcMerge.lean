import MainArcPartition

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}


def mainArcMinorErrors (T t X : ℝ) (N q : ℕ) (d : ℝ) : Prop :=
  ∀ a, admissible N q a → ‖mainArcMinor X T t q a N‖ ≤ d

lemma mainArcSpacing_eventually (th : θ < 1/2) (P : ℝ) :
    ∀ᶠ X : ℝ in atTop, let T := log X^P;
      ∀ q ∈ moduli X θ, 2*(T/X)*q*T*T < 1 := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_gt_atTop 2),
    major_log_saving th (P*3) 1] with X x1 lg b
  intro T q hq
  have xp : 0 < X := by linarith
  have lp : 0 < log X := by linarith
  have t : (q:ℝ) ≤ X^θ := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
  have h : (q:ℝ)*T^3 ≤ X/log X := by
    rw [rpow_one] at b
    refine le_trans ?_ b
    rw [Real.rpow_mul lp.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]
    exact mul_le_mul_of_nonneg_right t (by unfold T; positivity)
  calc
    _ = ((q:ℝ)*T^3)*(2/X) := by ring
    _ ≤ (X/log X)*(2/X) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2/log X := by field_simp
    _ < _ := (div_lt_iff₀ lp).mpr (by linarith)

lemma mainArcRows_merge {C D : ℝ} (xp : 0 < X) (ht : 1 ≤ T)
    (hu : ∀ q ∈ moduli X θ, 2*(T/X)*q*T*T < 1)
    (hm : rowEstimate (mainArcErrors T t) X θ b C)
    (hn : rowEstimate (mainArcMinorErrors T t) X θ b D) :
    rowEstimate (fullErrors t) X θ b (√(2*C^2+2*D^2)) := by
  obtain ⟨E,he,me⟩ := hm
  obtain ⟨F,hf,mf⟩ := hn
  refine ⟨fun n q => E n q + F n q,?_,?_⟩
  · intro n hN q hq
    refine ⟨add_nonneg (he n hN q hq).1 (hf n hN q hq).1,?_⟩
    intro a ha
    have hr := div_nonneg (zero_le_one.trans ht) xp.le
    rw [mainArcSplit (mem_Icc.mp hq).1 hr ht (hu q hq) (mem_Ioc.mp (mem_filter.mp hN).1).2 t a,
      add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add ((he n hN q hq).2 a ha) ((hf n hN q hq).2 a ha))
  · have h (n : ℕ) : rowError X θ b (fun n q => E n q + F n q) n ^ 2 ≤
        2 * rowError X θ b E n ^ 2 + 2 * rowError X θ b F n ^ 2 := by
      have s := sq_nonneg (rowError X θ b E n - rowError X θ b F n)
      simp only [rowError,mul_add,sum_add_distrib] at s ⊢
      linarith
    refine (sum_le_sum (fun n _ => h n)).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum,Real.sq_sqrt (by positivity)]
    linarith

end GoldbachReview
end
