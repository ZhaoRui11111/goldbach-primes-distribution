import GaussWindow
import KernelMass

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

variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}

lemma source_orthogonal (q : ℕ) [NeZero q] (c : Source → ℂ) :
    (∑ u : ZMod q, ‖∑ z ∈ arcSources q, c z * arcChar q z u‖^2) =
      (q.totient : ℝ) * ∑ z ∈ arcSources q, ‖c z‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [sum_comm]
  have pe (w : Source) :
      (∑ u : ZMod q, c z * arcChar q z u * (conj (c w) * conj (arcChar q w u))) =
        c z * conj (c w) * (if arcChar q z = arcChar q w then (q.totient : ℂ) else 0) := by
    rw [← sum_zmod_mul_conj_eq (arcChar q z) (arcChar q w), mul_sum]
    apply sum_congr rfl
    intro u _
    rw [Complex.star_def]
    ring
  simp_rw [pe]
  rw [sum_eq_single z]
  · simp only [ite_true]; ring
  · intro w hw ne
    simp [show arcChar q z ≠ arcChar q w from fun h => ne (arcChar_inj q hw hz h.symm)]
  · exact fun h => False.elim (h hz)
theorem numerator_bound (q : ℕ) [NeZero q] (v : Source → ℂ) :
    (∑ a : ZMod q, ‖∑ s ∈ arcSources q, arcFactor q a.val s * v s‖^2) ≤
    ∑ s ∈ arcSources q, (s.1:ℝ)/q.totient * ‖v s‖^2 := by
  let c := fun s => shiftedGaussSum (arcChar q s)⁻¹ 1 / (q.totient:ℂ) * v s
  have eq (a : ZMod q) (s : Source) : arcFactor q a.val s * v s = c s * arcChar q s a := by
    unfold arcFactor c
    rw [ZMod.natCast_zmod_val]
    ring
  simp_rw [eq]
  rw [source_orthogonal,mul_sum]
  have p : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  refine sum_le_sum fun s hs => ?_
  simp only [c,norm_mul,norm_div,Complex.norm_natCast,mul_pow,div_pow]
  have h := pow_le_pow_left₀ (norm_nonneg _) (arcGauss_bound hs) 2
  rw [sq_sqrt (Nat.cast_nonneg _)] at h
  calc
    _ ≤ (q.totient:ℝ)*((s.1:ℝ)/q.totient^2 * ‖v s‖^2) := by gcongr
    _ = _ := by field_simp

theorem numerators_interval (q : ℕ) [NeZero q] (v : Source → ℂ) :
    (∑ a ∈ Icc 0 q, ‖∑ s ∈ arcSources q, arcFactor q a s * v s‖^2) ≤
    2*∑ s ∈ arcSources q, (s.1:ℝ)/q.totient * ‖v s‖^2 := by
  let g := fun a : ZMod q => ‖∑ s ∈ arcSources q, arcFactor q a.val s * v s‖^2
  have e : Icc 0 q = range (q+1) := by ext; simp
  have p (a : ℕ) : ‖∑ s ∈ arcSources q, arcFactor q a s * v s‖^2 = g a := by
    unfold g
    simp only [arcFactor,ZMod.natCast_zmod_val]
  simp_rw [p]
  rw [e,sum_range_succ]
  have t : (∑ a ∈ range q, g a) = ∑ a : ZMod q, g a := by
    symm
    exact sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt)
      (fun _ _ _ _ h => ZMod.val_injective _ h)
      (fun a ha => ⟨a,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp ha)⟩)
      (fun a _ => by rw [ZMod.natCast_zmod_val])
  rw [t,two_mul]
  have l : g q ≤ ∑ a : ZMod q, g a := single_le_sum
    (f:=g) (fun _ _ => sq_nonneg _) (mem_univ _)
  exact add_le_add (numerator_bound q v) (l.trans (numerator_bound q v))

end
end GoldbachReview
