import MainArcBessel

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open MeasureTheory

variable {q d a h j N Q : ℕ} {X T t θ b A G P : ℝ}


/-- Include zero as the unique reduced fraction with denominator one. -/
def rowNumerators (d : ℕ) := (range d).filter fun a => a.Coprime d

lemma row_fraction_gcd (hd : d ∣ q) (ha : a.Coprime d) :
    (a*(q/d)).gcd q = q/d := by
  conv_lhs => arg 2; rw [← Nat.mul_div_cancel' hd]
  rw [Nat.gcd_mul_right,ha.gcd_eq_one,one_mul]

lemma row_fraction_eq (hq : 0 < q) (hd : d ∣ q) (a : ℕ) :
    ((a*(q/d):ℕ):ℝ)/q = (a:ℝ)/d := by
  have hp := Nat.pos_of_dvd_of_pos hd hq
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast (show a*(q/d)*d = a*q by rw [mul_assoc,Nat.div_mul_cancel hd])

theorem row_fraction_sum (hq : 0 < q) (F : ℕ → ℝ) :
    (∑ j ∈ range q, F j) =
    ∑ d ∈ q.divisors, ∑ a ∈ rowNumerators d, F (a*(q/d)) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun i _ => i.2 * (q / i.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,a⟩ hi
    obtain ⟨hd,ha⟩ := mem_sigma.mp hi
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hp := Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_dvd_of_pos hdq hq)
    exact mem_range.mpr ((Nat.mul_lt_mul_of_pos_right
      (mem_range.mp (mem_filter.mp ha).1) hp).trans_eq (Nat.mul_div_cancel' hdq))
  · rintro ⟨d,a⟩ hi ⟨e,c⟩ hj he
    obtain ⟨hd,ha⟩ := mem_sigma.mp hi
    obtain ⟨hg,hc⟩ := mem_sigma.mp hj
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have heq : e ∣ q := Nat.dvd_of_mem_divisors hg
    change a*(q/d) = c*(q/e) at he
    have hdiv : q/d = q/e := by
      rw [← row_fraction_gcd hdq (mem_filter.mp ha).2,he,row_fraction_gcd heq (mem_filter.mp hc).2]
    have eq := congrArg (q / ·) hdiv
    rw [Nat.div_div_self hdq hq.ne',Nat.div_div_self heq hq.ne'] at eq
    subst e
    have hp := Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_dvd_of_pos hdq hq)
    rw [Nat.eq_of_mul_eq_mul_right hp he]
  · intro j hj
    let g := j.gcd q
    have gp : 0 < g := Nat.gcd_pos_of_pos_right j hq
    have gd : g ∣ q := Nat.gcd_dvd_right j q
    refine ⟨⟨q/g,j/g⟩,mem_sigma.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd gd,hq.ne'⟩,mem_filter.mpr ⟨mem_range.mpr ?_,
        Nat.coprime_div_gcd_div_gcd gp⟩⟩,?_⟩
    · rw [Nat.div_lt_iff_lt_mul gp,Nat.div_mul_cancel gd]
      exact mem_range.mp hj
    · change j/g * (q/(q/g)) = j
      rw [Nat.div_div_self gd hq.ne',Nat.div_mul_cancel (Nat.gcd_dvd_left j q)]

end GoldbachReview
end
