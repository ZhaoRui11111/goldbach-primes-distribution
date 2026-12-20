import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview

open scoped ComplexConjugate Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- For G = Additive (DirichletCharacter ℂ f) × ℤ, the two components
    record the character product and the integer sum of heights. -/
theorem energyTriple (W : Finset G) :
    W.addEnergy W = ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W,
      if a+b-c ∈ W then 1 else 0 := by
  rw [addEnergy_eq_card_filter, card_filter]
  simp only [sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp_rw [show ∀ d, a+b=c+d ↔ a+b-c=d from
    fun d => by rw [sub_eq_iff_eq_add, add_comm d c]]
  rw [sum_ite_eq]

theorem energyRange (W : Finset G) :
    W.card^2 ≤ W.addEnergy W ∧ W.addEnergy W ≤ W.card^3 := by
  refine ⟨le_addEnergy_self, ?_⟩
  rw [energyTriple]
  calc
    _ ≤ ∑ _a ∈ W, ∑ _b ∈ W, ∑ _c ∈ W, (1 : ℕ) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
      split <;> simp
    _ = _ := by simp; ring

/-- Pair multiplicities give exactly the energy used for the fourth moment. -/
theorem pairEnergy (W : Finset G) :
    W.addEnergy W =
    ∑ t ∈ W + W, ((W ×ˢ W).filter fun z => z.1 + z.2 = t).card^2 :=
  addEnergy_eq_sum_sq' W W

theorem massLower (W : Finset G) (A : G → ℂ) (V : ℝ)
    (large : ∀ z ∈ W, V^2 ≤ ‖A z‖^2) :
    V^2 * W.addEnergy W ≤ ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, ‖A (a+b-c)‖^2 := by
  rw [energyTriple]
  simp only [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  split
  · rename_i h; simpa using large _ h
  · simp

variable {β : Type*}

omit [DecidableEq G] in
/-- The Fourier transform of the triple product on the full group. -/
lemma tripleKernel (W : Finset G) (t : G → ℂ)
    (ht : ∀ a b c, t (a+b-c) = t a * t b * conj (t c)) :
    (∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, t (a+b-c)) =
      (∑ a ∈ W, t a)^2 * conj (∑ a ∈ W, t a) := by
  rw [sq, map_sum, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun c _ => ht a b c

/-- General finite form of (13). The frequency index can be a pair (n,n').
    The two expansion hypotheses are identities, not analytic estimates. -/
theorem cubicTransfer (W : Finset G) (I : Finset β) (A : G → ℂ)
    (B : β → ℂ) (t : β → G → ℂ) (V : ℝ)
    (large : ∀ z ∈ W, V^2 ≤ ‖A z‖^2)
    (expansion : ∀ z, ((‖A z‖^2 : ℝ) : ℂ) = ∑ i ∈ I, B i * t i z)
    (characters : ∀ i ∈ I, ∀ a b c, t i (a+b-c) = t i a * t i b * conj (t i c)) :
    V^2 * W.addEnergy W ≤ ∑ i ∈ I, ‖B i‖ * ‖∑ a ∈ W, t i a‖^3 := by
  refine (massLower W A V large).trans ?_
  let X := ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, ‖A (a+b-c)‖^2
  have xp : 0 ≤ X := by unfold X; positivity
  have ex : (X : ℂ) =
      ∑ i ∈ I, B i * ((∑ a ∈ W, t i a)^2 * conj (∑ a ∈ W, t i a)) := by
    unfold X
    simp only [Complex.ofReal_sum, expansion]
    calc
      _ = ∑ i ∈ I, ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, B i * t i (a+b-c) := by
        rw [sum_comm (s := I)]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm (s := I)]
        exact sum_congr rfl fun b _ => sum_comm
      _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        rw [← tripleKernel W (t i) (characters i hi)]
        simp only [mul_sum]
  change X ≤ _
  calc
    X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg xp]
    _ ≤ _ := by
      rw [ex]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]
      exact le_of_eq (by ring)

/-- Explicit specialization: coefficients and phases of the original
    polynomial, with no expansion identity assumed of its square. -/
theorem cubicPolynomial (W : Finset G) (I : Finset β) (c : β → ℂ)
    (χ : β → G → ℂ) (V : ℝ)
    (large : ∀ z ∈ W, V^2 ≤ ‖∑ n ∈ I, c n * χ n z‖^2)
    (law : ∀ n ∈ I, ∀ a b d, χ n (a+b-d) = χ n a * χ n b * conj (χ n d)) :
    V^2 * W.addEnergy W ≤
      ∑ n ∈ I, ∑ m ∈ I, ‖c n‖ * ‖c m‖ * ‖∑ a ∈ W, χ n a * conj (χ m a)‖^3 := by
  let A := fun z => ∑ n ∈ I, c n * χ n z
  let B := fun nm : β × β => c nm.1 * conj (c nm.2)
  let t := fun (nm : β × β) z => χ nm.1 z * conj (χ nm.2 z)
  have ex (z : G) : ((‖A z‖^2 : ℝ) : ℂ) = ∑ i ∈ I ×ˢ I, B i * t i z := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold A
    rw [map_sum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    simp only [B,t,map_mul]
    ring
  have ch (i : β × β) (hi : i ∈ I ×ˢ I) (a b d : G) :
      t i (a+b-d) = t i a * t i b * conj (t i d) := by
    obtain ⟨hn,hm⟩ := mem_product.mp hi
    simp only [t, law _ hn, law _ hm, map_mul]
    ring
  have h := cubicTransfer W (I ×ˢ I) A B t V large ex ch
  simpa only [sum_product, B, t, norm_mul, Complex.norm_conj] using h

end GoldbachReview
