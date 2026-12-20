import PrimitiveSource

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
open scoped ArithmeticFunction.zeta


lemma e_lipschitz (x y : ℝ) : ‖e x - e y‖ ≤ 16 * |x-y| := by
  rw [show e x - e y = e y * (e (x-y)-1) by
    rw [mul_sub,← e_add,add_sub_cancel,mul_one],norm_mul,norm_e,one_mul]
  let z : ℂ := 2*↑π*↑(x-y)*Complex.I
  have h : ‖z‖ ≤ 8*|x-y| := by
    unfold z
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg pi_pos.le,
      Real.norm_eq_abs]
    norm_num
    exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _)
  by_cases b : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le b).trans (by linarith)
  · refine (norm_sub_le ..).trans ?_
    rw [norm_one,norm_e]
    linarith

def wind (j : ℤ) (n : ℕ) := e (log n/32*j)

lemma wind_step (j : ℤ) {n : ℕ} (hn : 0 < n) :
    ‖wind j (n+1) - wind j n‖ ≤
      (log ((n+1:ℕ):ℝ)-log n) * (|(j:ℝ)|/2) := by
  have d : 0 ≤ log ((n+1:ℕ):ℝ)-log n :=
    sub_nonneg.mpr (log_le_log (by positivity) (by simp))
  unfold wind
  refine (e_lipschitz _ _).trans_eq ?_
  rw [← sub_mul,abs_mul,← sub_div,abs_div,abs_of_nonneg d,abs_of_nonneg (by norm_num)]
  ring

lemma wind_variation {L N J : ℕ} (lp : 0 < L) (ln : L ≤ N)
    (width : log N-log L ≤ 16) {j : ℤ} (jp : |(j:ℝ)| ≤ 2*J) :
    (∑ i ∈ Ico L N, ‖wind j (i+1)-wind j i‖) ≤ 16*(J:ℝ) := by
  refine (sum_le_sum (s:=Ico L N) (fun i hi => wind_step j (lp.trans_le
    (mem_Ico.mp hi).1))).trans ?_
  rw [← sum_mul,sum_Ico_sub (fun n : ℕ => log (n:ℝ)) ln]
  exact mul_le_mul width (by linarith) (by positivity) (by norm_num)

variable {s t : Source} {D : ℝ}

def crossTerm (s t : Source) (n : ℕ) :=
  if n = 0 then 0 else originValue s n * conj (originValue t n)

lemma cross_prefix (a : ValidSource s D) (b : ValidSource t D) (d : 1 ≤ D)
    (ne : s ≠ t) (n : ℕ) :
    ‖∑ i ∈ range n, crossTerm s t i‖ ≤ 16*D*log (2*D) := by
  have h : (∑ i ∈ range n, crossTerm s t i) =
      ∑ i ∈ Ioc 0 (n-1), originValue s i * conj (originValue t i) := by
    rw [← sum_filter_of_ne (s:=range n) (f:=crossTerm s t) (p:=fun i => i ≠ 0)
      (by intro i _ hi z; simp [crossTerm,z] at hi)]
    refine sum_congr ?_ ?_
    · ext i; simp only [mem_filter,mem_range,mem_Ioc]; omega
    · intro i hi
      unfold crossTerm; rw [ite_eq_right (mem_Ioc.mp hi).1.ne']
  rw [h]
  exact source_cancellation a b d ne _ _

lemma cross_abel (a : ValidSource s D) (b : ValidSource t D) (d : 1 ≤ D)
    (ne : s ≠ t) {L N J : ℕ} (lp : 0 < L) (ln : L ≤ N)
    (width : log N-log L ≤ 16) {j : ℤ} (jp : |(j:ℝ)| ≤ 2*J) :
    ‖∑ i ∈ Icc L N, wind j i * crossTerm s t i‖ ≤
      (2+16*(J:ℝ))*(16*D*log (2*D)) := by
  let C := 16*D*log (2*D)
  have dp : 0 < D := by linarith
  have lg := log_nonneg (by linarith : 1 ≤ 2*D)
  have cp : 0 ≤ C := by unfold C; positivity
  have u (m n : ℕ) : ‖wind j m * ∑ i ∈ range n, crossTerm s t i‖ ≤ C := by
    rw [norm_mul,wind,norm_e,one_mul]
    exact cross_prefix a b d ne n
  have rem :
      ‖∑ i ∈ Ico L N, (wind j (i+1)-wind j i) * ∑ m ∈ range (i+1), crossTerm s t m‖ ≤
        16*(J:ℝ)*C := by
    refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (wind_variation lp ln width jp) cp))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (cross_prefix a b d ne _) (norm_nonneg _)
  have h := sum_Ico_by_parts (wind j) (crossTerm s t) (Nat.lt_succ_of_le ln)
  simp only [smul_eq_mul] at h
  rw [show Icc L N = Ico L (N+1) by ext; simp,h]
  refine (norm_sub_le ..).trans ((add_le_add
    ((norm_sub_le ..).trans (add_le_add (u _ _) (u _ _))) rem).trans_eq ?_)
  unfold C
  ring

lemma source_product (x y : SourcePoint) {n : ℕ} (hn : 0 < n) :
    sourcePhase n x * conj (sourcePhase n y) =
      wind (x.2-y.2) n * crossTerm x.1 y.1 n := by
  rw [sourcePhase,sourcePhase,map_mul,crossTerm,ite_eq_right hn.ne',wind,
    Int.cast_sub,mul_sub,sub_eq_add_neg,e_add,e_neg,Complex.star_def]
  ring

theorem off_block {W : Finset SourcePoint} {J L N : ℕ} (b : SourceBox W J D)
    (lp : 0 < L) (ln : L ≤ N) (width : log N-log L ≤ 16)
    {x y : SourcePoint} (hx : x ∈ W) (hy : y ∈ W) (ne : x.1 ≠ y.1) :
    ‖∑ n ∈ Icc L N, sourcePhase n x * conj (sourcePhase n y)‖ ≤
      288*D*J*log (2*D) := by
  have jp : |((x.2-y.2:ℤ):ℝ)| ≤ 2*J := by
    rw [Int.cast_sub]
    exact (abs_sub ..).trans (by linarith [b.height x hx,b.height y hy])
  have rw₁ := sum_congr (s₁:=Icc L N) rfl (fun n hn =>
    source_product x y (lp.trans_le (mem_Icc.mp hn).1))
  rw [rw₁]
  refine (cross_abel (b.valid x hx) (b.valid y hy) b.d1 ne lp ln width jp).trans ?_
  have d := b.d1
  have j : (1:ℝ) ≤ J := by exact_mod_cast b.j1
  have lg := log_nonneg (by linarith : 1 ≤ 2*D)
  exact (mul_le_mul_of_nonneg_right (show 2+16*(J:ℝ) ≤ 18*J by linarith)
    (by positivity : 0 ≤ 16*D*log (2*D))).trans_eq (by ring)

end
end GoldbachReview
