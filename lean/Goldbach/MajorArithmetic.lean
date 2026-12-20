import WindowSplit

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview


variable {x y : ℝ} {q a N : ℕ}

lemma tau_ge_one_major (hq : 0 < q) : 1 ≤ tau q := by
  have t : 1 ≤ q.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hq.ne'⟩
  unfold tau
  exact_mod_cast t

/-- The extra divisor-count weight is harmless in the harmonic moment. -/
lemma major_totient_tau (hq : 0 < q) : (q:ℝ) ≤ tau q * q.totient := by
  have h : q ≤ q.divisors.card * q.totient := calc
    _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d ∈ q.divisors, q.totient := by
      refine sum_le_sum fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hq)
        (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp
  unfold tau
  exact_mod_cast h

lemma major_congruence_count (q : ℕ) (N a : ℕ) :
    ((Icc 1 N).filter fun n => n ≡ a [MOD q]).card ≤ N / q + 1 := by
  let S := (Icc 1 N).filter fun n => n ≡ a [MOD q]
  have inj : Set.InjOn (fun n : ℕ => n / q) (S : Set ℕ) := by
    intro i hi j hj e
    have m : i % q = j % q := ((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2).symm
    change i / q = j / q at e
    have h := Nat.mod_add_div i q
    rw [m,e,Nat.mod_add_div] at h
    exact h.symm
  have sub : S.image (fun n => n / q) ⊆ range (N / q + 1) := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Icc.mp (mem_filter.mp hn).1).2))
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans_eq (card_range _))

lemma major_congruence_real (hq : 0 < q) (h : (q:ℝ) ≤ x)
    (hn : (N:ℝ) ≤ x) (a : ℕ) :
    (((Icc 1 N).filter fun n => n ≡ a [MOD q]).card : ℝ) ≤ 2*x/q := by
  have u : ((N / q:ℕ):ℝ) * q ≤ x := by
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self N q) hn
  refine (Nat.cast_le.mpr (major_congruence_count q N a)).trans ?_
  rw [Nat.cast_add,Nat.cast_one,le_div_iff₀ (by positivity : 0 < (q:ℝ))]
  linarith

lemma major_harmonic (x1 : 1 ≤ x) (N : ℕ) (le : (N:ℝ) ≤ x) (k : ℕ) :
    (∑ n ∈ Icc 1 N, tau n^k/n) ≤ (1+log x)^(2^k:ℕ) := by
  have h := LixiangAnalyticNumberTheory.DivisorProblems.sum_card_divisors_pow_div_le k N
  refine h.trans (pow_le_pow_left₀ (by linarith [log_natCast_nonneg N]) (add_le_add le_rfl ?_) _)
  rcases Nat.eq_zero_or_pos N with e|p
  · simpa [e] using log_nonneg x1
  · exact log_le_log (by positivity) le

end GoldbachReview
end
