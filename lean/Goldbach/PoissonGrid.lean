import PrimeLayer
import Mathlib.Analysis.Fourier.PoissonSummation


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter Asymptotics

variable {q : ℕ} [NeZero q] {p : Poly} {j : ℤ} {F : 𝓢(ℝ, ℂ)}

/-- The Schwartz function is in coordinates y=n/q. The conductor is
    absorbed in F, so Poisson uses the integer lattice on every residue. -/
structure Grid (q : ℕ) (j : ℤ) (p : Poly) (F : 𝓢(ℝ, ℂ)) : Prop where
  neg : ∀ t : ℝ, t < 0 → F t = 0
  samples : ∀ n : ℕ, F ((n:ℝ)/q) =
    if n ∈ p.I then p.c n * e (log n / 32 * j) else 0

theorem Grid.residue (g : Grid q j p F) {a : ℕ} (ha : a < q) :
    (∑' k : ℤ, F ((a:ℝ)/q+k)) =
      ∑ n ∈ p.I with n % q = a, p.c n * e (log n/32*j) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let S := p.I.filter fun n => n % q = a
  let f (n : ℕ) : ℤ := ↑(n/q)
  have aux (n : ℕ) (hn : n ∈ S) : a + q*(n/q) = n := by
    rw [← (mem_filter.mp hn).2]; exact Nat.mod_add_div ..
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro n hn m hm eq
    have h : n/q = m/q := by exact_mod_cast (show ((n/q:ℕ):ℤ) = ↑(m/q:ℕ) from eq)
    exact (aux n hn).symm.trans ((congrArg (fun k => a+q*k) h).trans (aux m hm))
  rw [tsum_eq_sum (s := S.image f) ?_, sum_image inj]
  · refine sum_congr rfl fun n hn => ?_
    have t : (a:ℝ)+q*(↑(n/q:ℕ):ℝ) = n := by exact_mod_cast aux n hn
    have eq : (a:ℝ)/q + f n = (n:ℝ)/q := by
      unfold f
      rw [Int.cast_natCast]
      field_simp
      linarith
    rw [eq,g.samples,ite_eq_left (mem_filter.mp hn).1]
  · intro k hk
    rcases lt_or_ge k 0 with neg|nonneg
    · apply g.neg
      have ak : (a:ℝ) < q := by exact_mod_cast ha
      have tk : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [(div_lt_one qp).mpr ak]
    · let n := a + q*k.toNat
      have eq : (a:ℝ)/q + k = (n:ℝ)/q := by
        have h : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg nonneg
        unfold n
        push_cast
        rw [h]
        field_simp
      rw [eq, g.samples, ite_eq_right]
      intro hn
      apply hk
      have nmod : n % q = a := by simp [n, Nat.mod_eq_of_lt ha]
      have nd : n / q = k.toNat := by
        have l := Nat.mod_add_div n q
        rw [nmod] at l
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.add_left_cancel l)
      exact mem_image.mpr ⟨n, mem_filter.mpr ⟨hn,nmod⟩, by
        unfold f
        rw [nd, Int.toNat_of_nonneg nonneg]⟩

lemma fourier_sum (F : 𝓢(ℝ, ℂ)) : Summable fun n : ℤ => (𝓕 F) n :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (((𝓕 F).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

lemma unit_wave (x : ℝ) (n : ℤ) :
    fourier n (x : UnitAddCircle) = e (n*x) := by
  rw [fourier_coe_apply, e]
  push_cast
  congr 1
  ring

lemma wave_summable (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Summable fun n : ℤ => (𝓕 F) n * fourier n (x : UnitAddCircle) := by
  refine Summable.of_norm_bounded (fourier_sum F).norm fun i => ?_
  rw [norm_mul, unit_wave, norm_e, mul_one]

lemma gauss_fourier (χ : DirichletCharacter ℂ q) (l : ℤ) :
    (∑ a ∈ range q, χ a * fourier l (((a:ℝ)/q : ℝ) : UnitAddCircle)) =
      shiftedGaussSum χ (l : ZMod q) := by
  rw [gaussSum_int_eq_sum_range]
  refine sum_congr rfl fun a _ => ?_
  rw [fourier_coe_apply]
  push_cast
  congr 2
  ring

/-- Exact character Poisson formula before using primitivity. -/
theorem Grid.poisson (g : Grid q j p F) (z : Sample q) (hj : z.2 = j) :
    p.eval z = ∑' l : ℤ, shiftedGaussSum (ch z) (l : ZMod q) * (𝓕 F) l := by
  have qp : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have residue (a : ℕ) (ha : a ∈ range q) :
      (∑ n ∈ p.I with n%q = a, p.c n * phase q n z) =
      ch z a * ∑' l : ℤ, (𝓕 F) l * fourier l (((a:ℝ)/q : ℝ) : UnitAddCircle) := by
    rw [← F.tsum_eq_tsum_fourier, g.residue (mem_range.mp ha), mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have h : (a : ZMod q) = n := by
      rw [← (mem_filter.mp hn).2, ZMod.natCast_mod]
    rw [phase,wave,hj,h]
    ring
  have maps : ∀ n ∈ p.I, n%q ∈ range q := fun n _ => mem_range.mpr (Nat.mod_lt n qp)
  let g₁ (a : ℕ) (l : ℤ) := ch z a * ((𝓕 F) l * fourier l (((a:ℝ)/q : ℝ) : UnitAddCircle))
  have gs (a : ℕ) (_ : a ∈ range q) : Summable (g₁ a) :=
    (wave_summable F _).mul_left _
  unfold Poly.eval
  rw [← sum_fiberwise_of_maps_to (g := fun n => n%q) maps, sum_congr rfl residue]
  refine Eq.trans ?_ ((Summable.tsum_finsetSum gs).symm.trans ?_)
  · exact sum_congr rfl fun a _ => ((wave_summable F _).tsum_mul_left _).symm
  · refine tsum_congr fun l => ?_
    rw [← gauss_fourier, sum_mul]
    exact sum_congr rfl fun a _ => by unfold g₁; ring

end
end GoldbachReview
