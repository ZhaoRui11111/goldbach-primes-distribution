import RowFractions

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open MeasureTheory

variable {q d a h j N Q : ℕ} {X T t θ b A G P : ℝ}


def rowModWeight (b : ℝ) (q : ℕ) := tau q ^ b / q

def rowMultiplicity (Q : ℕ) (b : ℝ) (d : ℕ) :=
  ∑ q ∈ Icc 1 Q with d ∣ q, rowModWeight b q

lemma rowModWeight_nonneg (b : ℝ) (q : ℕ) : 0 ≤ rowModWeight b q := by
  unfold rowModWeight tau
  positivity

lemma rowMultiplicity_nonneg (Q : ℕ) (b : ℝ) (d : ℕ) :
    0 ≤ rowMultiplicity Q b d :=
  sum_nonneg fun _ _ => rowModWeight_nonneg _ _

lemma row_divisors (hq : q ∈ Icc 1 Q) :
    q.divisors = (Icc 1 Q).filter fun d => d ∣ q := by
  ext d
  obtain ⟨hp,hu⟩ := mem_Icc.mp hq
  rw [Nat.mem_divisors,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans hu⟩,h.1⟩,
    fun h => ⟨h.2,(show 0 < q from hp).ne'⟩⟩

theorem row_weight_reorder (Q : ℕ) (b : ℝ) (F : ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q, rowModWeight b q * ∑ d ∈ q.divisors, F d) =
    ∑ d ∈ Icc 1 Q, rowMultiplicity Q b d * F d := by
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q with d ∣ q, rowModWeight b q * F d := by
      exact sum_congr rfl fun q hq => by rw [row_divisors hq,mul_sum]
    _ = _ := by
      simp only [rowMultiplicity,sum_mul,sum_filter,ite_mul,zero_mul]
      rw [sum_comm]

lemma row_multiples (hp : 0 < d) (Q : ℕ) (F : ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q with d ∣ q, F q) = ∑ h ∈ Icc 1 (Q/d), F (d*h) := by
  symm
  refine sum_bij (fun h _ => d*h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro h hh
    obtain ⟨l,u⟩ := mem_Icc.mp hh
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp l,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp u⟩,Nat.dvd_mul_right _ _⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e
  · intro q hq
    obtain ⟨t,hd⟩ := mem_filter.mp hq
    obtain ⟨l,u⟩ := mem_Icc.mp t
    exact ⟨q/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l hd) hp,
      Nat.div_le_div_right u⟩, Nat.mul_div_cancel' hd⟩

lemma rowModWeight_product (hd : 0 < d) (hh : 0 < h) (b : ℝ) :
    rowModWeight b (d*h) ≤ (tau d^⌈b⌉₊ / d) * (tau h^⌈b⌉₊ / h) := by
  have u : tau (d*h) ≤ tau d * tau h := by
    unfold tau
    exact_mod_cast LixiangAnalyticNumberTheory.DivisorProblems.card_divisors_mul_le d h
  have t := tau_ge_one_major (Nat.mul_pos hd hh)
  rw [rowModWeight,div_mul_div_comm,Nat.cast_mul,← mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have v : tau (d*h)^b ≤ tau (d*h)^⌈b⌉₊ := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le t (Nat.le_ceil b)
  exact v.trans (pow_le_pow_left₀ (zero_le_one.trans t) u _)

theorem rowMultiplicity_bound (x1 : 1 ≤ X) (qx : (Q:ℝ) ≤ X)
    (hd : 0 < d) (b : ℝ) :
    rowMultiplicity Q b d ≤ (tau d^⌈b⌉₊ / d) * (1+log X)^(2^⌈b⌉₊:ℕ) := by
  rw [rowMultiplicity,row_multiples hd]
  refine (sum_le_sum fun h hh => rowModWeight_product hd (mem_Icc.mp hh).1 b).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (major_harmonic x1 _
    ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans qx) _) (by unfold tau; positivity)

end GoldbachReview
end
