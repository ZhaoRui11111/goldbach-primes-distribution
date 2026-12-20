import MajorOrthogonality

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.AnalyticTools.Summation
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {q l h s N : ℕ}


def majorCenter (q l : ℕ) (z : ℤ) :=
  ∑ a ∈ range (q*l) with a.Coprime l, e ((a:ℝ)*z/(q*l:ℕ))

def majorOrthogonal (q s : ℕ) (z : ℤ) : ℂ :=
  if ((q*s:ℕ):ℤ) ∣ z then ((q*s:ℕ):ℂ) else 0

lemma major_multiples_orthogonal (qp : 0 < q) (lp : 0 < l) (dh : h ∣ l) (z : ℤ) :
    (∑ a ∈ range (q*l) with h ∣ a, e ((a:ℝ)*z/(q*l:ℕ))) =
    majorOrthogonal q (l/h) z := by
  have hp := Nat.pos_of_dvd_of_pos dh lp
  have sp := Nat.div_pos (Nat.le_of_dvd lp dh) hp
  have e : q*l = h*(q*(l/h)) := by rw [mul_left_comm,Nat.mul_div_cancel' dh]
  rw [e,major_center_restrict hp,major_integer_orthogonality (Nat.mul_pos qp sp)]
  rfl

theorem major_center_mobius (qp : 0 < q) (lp : 0 < l) (z : ℤ) :
    majorCenter q l z =
    ∑ h ∈ l.divisors, (μ h:ℂ) * majorOrthogonal q (l/h) z := by
  let F := fun a : ℕ => e ((a:ℝ)*z/(q*l:ℕ))
  calc
    _ = ∑ a ∈ range (q*l), (∑ h ∈ l.divisors with h ∣ a, (μ h:ℂ)) * F a := by
      rw [majorCenter,sum_filter]
      refine sum_congr rfl fun a _ => ?_
      rw [major_mobius_indicator lp]
      split <;> simp [F]
    _ = _ := by
      simp only [sum_filter,sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun h hh => ?_
      rw [← major_multiples_orthogonal qp lp (Nat.dvd_of_mem_divisors hh) z,
        sum_filter,mul_sum]
      exact sum_congr rfl fun a _ => by split <;> simp [F]

lemma major_swap_divisors (N : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ l ∈ Icc 1 N, ∑ h ∈ l.divisors, F h (l/h)) =
    ∑ s ∈ Icc 1 N, ∑ h ∈ Icc 1 (N/s), F h s := by
  rw [← sum_Icc_divisors_mul N N (fun s h => F h s)]
  refine sum_congr rfl fun l hl => ?_
  rw [filter_true_of_mem (fun s hs =>
    (Nat.le_of_dvd (mem_Icc.mp hl).1 (Nat.dvd_of_mem_divisors hs)).trans (mem_Icc.mp hl).2)]
  exact (Nat.sum_divisorsAntidiagonal F).symm.trans (Nat.sum_divisorsAntidiagonal' F)

/-- Equation (3), with a real truncation parameter and an arbitrary signed
    integer z. The coefficient is exactly the one used in majorContribution. -/
theorem major_inversion (qp : 0 < q) (T : ℝ) (z : ℤ) :
    (∑ l ∈ Icc 1 ⌊T⌋₊, majorCenter q l z) =
      ∑ s ∈ Icc 1 ⌊T⌋₊ with ((q*s:ℕ):ℤ) ∣ z, (q:ℂ)*s*majorMobius T s := by
  refine (sum_congr rfl (fun l hl => major_center_mobius qp (mem_Icc.mp hl).1 z)).trans ?_
  rw [major_swap_divisors ⌊T⌋₊ (fun h s => (μ h:ℂ) * majorOrthogonal q s z),sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul,majorMobius,Nat.floor_div_natCast,majorOrthogonal]
  split <;> simp [mul_comm]

end GoldbachReview
end
