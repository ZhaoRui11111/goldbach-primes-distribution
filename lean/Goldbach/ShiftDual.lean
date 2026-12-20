import CircleGoals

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



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Finset SourcePoint} {u : SourcePoint → E} {C U M : ℝ}

lemma shift_adjoint (p : 0 ≤ U) (bound : ∀ b : SourcePoint → ℂ, ‖∑ z ∈ S, b z • u z‖^2 ≤
    U * ∑ z ∈ S, ‖b z‖^2) {g : E →L[ℂ] ℂ} (hg : ‖g‖ ≤ 1) :
    ∑ z ∈ S, ‖g (u z)‖^2 ≤ U := by
  let a := ∑ z ∈ S, ‖g (u z)‖^2
  have h := bound fun z => conj (g (u z))
  simp only [Complex.norm_conj] at h
  let w := ∑ z ∈ S, conj (g (u z)) • u z
  have e : g w = (a:ℂ) := by
    simp only [w,a,map_sum,map_smul,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_pow]
    exact sum_congr rfl fun z _ => by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have r := pow_le_pow_left₀ (norm_nonneg (g w))
    ((g.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hg)) 2
  rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs] at r
  have b : a^2 ≤ U*a := r.trans h
  change a ≤ U
  rcases le_or_gt a 0 with l|l
  · exact l.trans p
  exact le_of_mul_le_mul_right (by rwa [← sq]) l

theorem shift_dual {b : SourcePoint → ℂ}
    (moment : (∑ z ∈ S, ‖b z‖^(31/16:ℝ)) ≤ C)
    (up : 0 ≤ U) (mp : 0 ≤ M)
    (bound : ∀ a : SourcePoint → ℂ, ‖∑ z ∈ S, a z • u z‖^2 ≤ U * ∑ z ∈ S, ‖a z‖^2)
    (column : ∀ z ∈ S, ‖u z‖^2 ≤ M) :
    ‖∑ z ∈ S, b z • u z‖^2 ≤ C^(32/31:ℝ) * U^(30/31:ℝ) * M^(1/31:ℝ) := by
  obtain ⟨g,hg,eq⟩ := exists_dual_vector'' ℂ (∑ z ∈ S, b z • u z)
  have c (z) (hz : z ∈ S) : ‖g (u z)‖^2 ≤ M :=
    (pow_le_pow_left₀ (norm_nonneg _) ((g.le_opNorm (u z)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hg)) 2).trans (column z hz)
  have t := dual_test moment (shift_adjoint up bound hg) c mp
  simp only [map_sum,map_smul,smul_eq_mul] at eq
  rwa [eq,RCLike.norm_ofReal,sq_abs] at t


end
end GoldbachReview
