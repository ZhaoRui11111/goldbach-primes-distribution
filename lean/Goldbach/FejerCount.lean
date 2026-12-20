import FejerPoint

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

lemma fejer_interval_count {r : ℕ} (qp : 0 < q) (ab : a ≤ b)
    (S : Finset ℕ) (m : ∀ n ∈ S, n ≡ r [MOD q])
    (h : ∀ n ∈ S, (n:ℝ) ∈ Set.Icc a b) :
    (S.card:ℝ) ≤ (b-a)/q+1 := by
  have p : 0 < (q:ℝ) := by exact_mod_cast qp
  rcases S.eq_empty_or_nonempty with e|ne
  · rw [e,card_empty,Nat.cast_zero]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr ab) p.le) zero_le_one
  let k := S.min' ne
  let j := S.max' ne
  have kl : k ∈ S := S.min'_mem _
  have ju : j ∈ S := S.max'_mem _
  have d (n : ℕ) (hn : n ∈ S) : r%q + q*(n/q) = n :=
    (congrArg (· + q*(n/q)) (m n hn).symm).trans (Nat.mod_add_div n q)
  have s : S.card ≤ (Icc (k/q) (j/q)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n/q)
    · intro n hn
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (S.min'_le n hn),
        Nat.div_le_div_right (S.le_max' n hn)⟩
    · intro n hn t ht eq
      change n/q = t/q at eq
      have v := d n hn
      rw [eq,d t ht] at v
      exact v.symm
  have up : k/q ≤ j/q := Nat.div_le_div_right (S.min'_le j ju)
  have e : ((Icc (k/q) (j/q)).card:ℝ) = ((j/q:ℕ):ℝ)+1-((k/q:ℕ):ℝ) := by
    rw [Nat.card_Icc,Nat.cast_sub (by omega)]
    push_cast
    ring
  have g (n : ℕ) (hn : n ∈ S) :
      ((r%q:ℕ):ℝ) + q*((n/q:ℕ):ℝ) = n := by exact_mod_cast d n hn
  refine (Nat.cast_le.mpr s : (S.card:ℝ) ≤ _).trans ?_
  rw [e,← sub_le_iff_le_add,le_div_iff₀ p]
  linarith [g j ju,g k kl,(h j ju).2,(h k kl).1]

end
end GoldbachReview
