import GridShiftFiber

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



variable {q g : ℕ} {Q X T x y : ℝ} {p u : ℕ × ℕ}

lemma grid_tau_sqrt {d : ℕ} (dp : 0 < d) : tau d ≤ 2*√d := by
  let S := Icc 1 ⌊√(d:ℝ)⌋₊
  have h : d.divisors ⊆ S ∪ S.image (fun i => d/i) := by
    intro i hi
    have e := (Nat.mem_divisors.mp hi).1
    have ip := Nat.pos_of_dvd_of_pos e dp
    by_cases l : (i:ℝ) ≤ √d
    · exact mem_union_left _ (mem_Icc.mpr ⟨ip,(Nat.le_floor_iff (sqrt_nonneg _)).mpr l⟩)
    have b : ((d/i:ℕ):ℝ) ≤ √d := by
      by_contra! z
      have m := (mul_lt_mul_of_pos_left z (by positivity : 0 < √(d:ℝ))).trans
        (mul_lt_mul_of_pos_right (not_le.mp l) ((sqrt_nonneg _).trans_lt z))
      rw [mul_self_sqrt (Nat.cast_nonneg _),← Nat.cast_mul,Nat.mul_div_cancel' e] at m
      exact (lt_irrefl _ m)
    exact mem_union_right _ (mem_image.mpr ⟨d/i,mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd dp e) ip,(Nat.le_floor_iff (sqrt_nonneg _)).mpr b⟩,
      Nat.div_div_self e dp.ne'⟩)
  have t := (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  unfold tau
  refine (Nat.cast_le.mpr t).trans ?_
  simp only [S,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_add]
  linarith [Nat.floor_le (sqrt_nonneg (d:ℝ))]

lemma GridLine.exclude (qp : 0 < q) (xp : 0 < X)
    (h : GridLine q g Q p y) (m : x ∈ minorAway p.1 T (T/(2*X))) :
    √T ≤ 2 * √(↑(q/g):ℝ) * (1+X*|x-y|) := by
  have gp := h.gpos
  have rp : 0 < q/g := Nat.pos_of_mul_pos_left (show 0 < g*(q/g) by rw [h.recip]; exact qp)
  have l : 1 ≤ (↑(q/g):ℝ) := by exact_mod_cast rp
  have big := one_le_sqrt.mpr l
  have w : 0 ≤ X*|x-y| := by positivity
  rcases le_total (↑(q/g):ℝ) T with a|b
  · have e : ∃ n : ℤ, y = (n:ℝ)/(p.1 * ↑(q/g)) := by
      obtain ⟨c,hc⟩ := h.equation qp
      have t : (p.1:ℝ) * ↑(q/g) = (q:ℝ) * ↑(p.1/g) := by
        exact_mod_cast (show p.1 * (q/g) = q * (p.1/g) by
          calc
            _ = g * (p.1/g) * (q/g) := by rw [h.cancel]
            _ = _ := by rw [mul_right_comm,h.recip])
      refine ⟨c*↑(p.1/g) - ↑(q/g)*↑p.2,?_⟩
      have dp := h.dp
      rw [eq_div_iff (by positivity),t,← mul_assoc,hc]
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    obtain ⟨n,hn⟩ := e
    have j := m _ rp a n
    rw [← hn,div_lt_iff₀ (by positivity)] at j
    have sl : √T ≤ T := by nlinarith [sq_sqrt (zero_le_one.trans (l.trans a)),l.trans a]
    refine sl.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right big w]
  · nlinarith [sqrt_le_sqrt b,mul_nonneg (sqrt_nonneg (↑(q/g):ℝ)) w]

lemma grid_tau_pos {d : ℕ} (dp : 0 < d) : 0 < tau d := zero_lt_one.trans_le (tau_ge_one_major dp)

lemma GridLine.near_weight (qp : 0 < q) (xp : 0 < X) (tp : 0 < T)
    (h : GridLine q g Q p y) (m : x ∈ minorAway p.1 T (T/(2*X))) :
    (tau p.1)⁻¹ * ((q:ℝ)*(1+X*|x-y|))⁻¹ ≤ 4/(g*tau q*√T) := by
  have gp := h.gpos
  have a := grid_tau_pos h.dp
  have b := grid_tau_pos qp
  have rp : 0 < q/g := Nat.pos_of_mul_pos_left (show 0 < g*(q/g) by rw [h.recip]; exact qp)
  have t : tau q ≤ tau p.1 * (2*√(↑(q/g):ℝ)) := by
    have z : tau q ≤ tau g * tau (q/g) := by
      have l := LixiangAnalyticNumberTheory.DivisorProblems.card_divisors_mul_le g (q/g)
      rw [h.recip] at l
      unfold tau
      exact_mod_cast l
    exact z.trans (mul_le_mul (tau_mono ⟨p.1/g,h.cancel.symm⟩ h.dp) (grid_tau_sqrt rp)
      (grid_tau_pos rp).le a.le)
  rw [← mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_assoc]
  calc
    _ ≤ (g:ℝ) * ((tau p.1 * (2*√(↑(q/g):ℝ))) *
        (2*√(↑(q/g):ℝ)*(1+X*|x-y|))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul t (h.exclude qp xp m) (sqrt_nonneg _) (by positivity)) (by positivity)
    _ = 4 * (tau p.1 * ((g:ℝ)*↑(q/g)*(1+X*|x-y|))) := by
      ring_nf
      rw [sq_sqrt (by positivity)]
      ring
    _ = _ := by rw [← Nat.cast_mul,h.recip]

end
end GoldbachReview
