import GridShiftGroup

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

lemma grid_positive (xp : 1 ≤ X) (tp : 0 < T) (Qp : 0 < Q) (Qb : Q^2 ≤ X)
    (qp : 0 < q) (qb : (q:ℝ) ≤ X)
    (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℝ)
    (h : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      x ∈ minorAway p.1 T (T/(2*X)) ∧ ∃ a : ℤ, v p = (a:ℝ)/q - (p.2:ℝ)/p.1) :
    (∑ p ∈ S, gridMass q X x p (v p)) ≤ gridCost X T Q := by
  let d := fun p : ℕ × ℕ => q.gcd p.1
  have hd : ∀ p ∈ S, d p ∈ q.divisors :=
    fun p _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,qp.ne'⟩
  have group (g : ℕ) (hg : g ∈ q.divisors) :
      ∑ p ∈ S with d p = g, gridMass q X x p (v p) ≤
        4/(tau q*√T) + 4*(1+log X)*Q^2/X * (1/g) := by
    apply grid_group xp tp Qp Qb qp (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 qp)
    intro p hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    obtain ⟨l,r,b,c,f,t⟩ := h _ m
    exact ⟨⟨l,r,b,c,e,t⟩,f⟩
  have H : ∑ g ∈ q.divisors, (1:ℝ)/g ≤ 1+log X := by
    have sub : q.divisors ⊆ Icc 1 q := by
      intro g hg
      have dv := (Nat.mem_divisors.mp hg).1
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv qp,Nat.le_of_dvd qp dv⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
    simpa using major_harmonic xp q qb 0
  have l := log_nonneg xp
  have b := grid_tau_pos qp
  rw [← sum_fiberwise_of_maps_to hd]
  refine (sum_le_sum group).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,gridCost]
  apply add_le_add
  · change tau q * _ ≤ _
    exact le_of_eq (by field_simp)
  · refine (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq ?_
    ring

variable {σ : ℝ}

theorem grid_shift_point (xp : 1 ≤ X) (tp : 0 < T) (Qp : 0 < Q) (Qb : Q^2 ≤ X)
    (qp : 0 < q) (qb : (q:ℝ) ≤ X) (sg : σ = 1 ∨ σ = -1)
    (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℝ)
    (h : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      x ∈ minorAway p.1 T (T/(2*X)) ∧ ∃ a : ℤ, v p = (a:ℝ)/q - σ*((p.2:ℝ)/p.1)) :
    (∑ p ∈ S, (tau p.1)⁻¹ * ((q:ℝ)*(1+X*|x-v p|))⁻¹) ≤ gridCost X T Q := by
  rcases sg with rfl|rfl
  · simp only [one_mul] at h
    exact grid_positive xp tp Qp Qb qp qb S v h
  have w : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ Q ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      -x ∈ minorAway p.1 T (T/(2*X)) ∧ ∃ a : ℤ, -v p = (a:ℝ)/q - (p.2:ℝ)/p.1 := by
    intro p hp
    obtain ⟨l,r,b,c,m,a,e⟩ := h p hp
    refine ⟨l,r,b,c,?_, -a,by rw [e,Int.cast_neg]; ring⟩
    intro d dp dt n
    have t := m d dp dt (-n)
    rw [Int.cast_neg,neg_div,← abs_neg,neg_sub] at t
    rw [sub_eq_add_neg,add_comm]
    rwa [sub_eq_add_neg] at t
  have z := grid_positive xp tp Qp Qb qp qb S (fun p => -v p) w
  simpa only [gridMass,neg_sub_neg,abs_sub_comm x] using z

end
end GoldbachReview
