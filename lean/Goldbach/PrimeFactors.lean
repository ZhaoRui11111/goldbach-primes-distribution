import DyadicIdentity


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

def Cutoff.packet (c : Cutoff) (f : ArithmeticFunction ℝ) (j : ℕ) : Poly where
  I := (Icc 1 (2*2^j)).filter (fun n => c.piece f j n ≠ 0)
  c n := ↑(c.piece f j n)

variable {c : Cutoff} {f : ArithmeticFunction ℝ} {j n U : ℕ}

lemma Cutoff.active (hn : n ∈ (c.packet f j).I) :
    c.weight j n ≠ 0 ∧ f n ≠ 0 := by
  have h : c.weight j n * f n ≠ 0 := (mem_filter.mp hn).2
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

theorem Cutoff.packet_exact (c : Cutoff) (f : ArithmeticFunction ℝ) (j n : ℕ) :
    (if n ∈ (c.packet f j).I then (c.packet f j).c n else 0) = ↑(c.piece f j n) := by
  split
  · rfl
  · rename_i h
    have z : c.piece f j n = 0 := by
      by_contra ne
      have nz : n ≠ 0 := by intro e; simp [e] at ne
      have w : c.weight j n ≠ 0 := left_ne_zero_of_mul (show c.weight j n * f n ≠ 0 from ne)
      have le : n ≤ 2*2^j := by exact_mod_cast (c.support w).2
      exact h (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero nz,le⟩,ne⟩)
    simp [z]

lemma Cutoff.packet_bound (c : Cutoff) (f : ArithmeticFunction ℝ) (j n : ℕ) :
    ‖(c.packet f j).c n‖ ≤ |f n| := by
  change ‖((c.weight j n * f n : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (c.abs_le j n)

lemma cutMu_le_one (U n : ℕ) : |cutMu U n| ≤ 1 := by
  change |if n ≤ U then (μ n : ℝ) else 0| ≤ 1
  split
  · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  · norm_num

lemma Cutoff.mu_small (hn : n ∈ (c.packet (cutMu U) j).I) :
    (2:ℝ)^j ≤ 2*U := by
  obtain ⟨w,a⟩ := Cutoff.active hn
  have un : n ≤ U := by
    by_contra t
    apply a
    simp [cutMu,t]
  have h : (n:ℝ) ≤ U := by exact_mod_cast un
  linarith [(c.support w).1]

/-- The three input types of the five-term expansion have a common
    coefficient bound on the actual support of the box. -/
def InputKind (U : ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  f = cutMu U ∨ f = (ζ : ArithmeticFunction ℝ) ∨ f = ArithmeticFunction.log

theorem inputFactors {ι : Type*} {s : Finset ι} {f : ι → ArithmeticFunction ℝ}
    {k : ι → ℕ} {X A : ℝ} (q : ℕ) (c : Cutoff) (a : LogBudget X A)
    (size : s.card ≤ 10) (kind : ∀ i ∈ s, InputKind U (f i))
    (bound : ∀ i ∈ s, (2:ℝ)^(k i) ≤ X^2) :
    Factors q s (fun i => c.packet (f i) (k i)) (fun i => (2:ℝ)^(k i)) (1+2*log X) := by
  have x := log_pos a.scale
  refine ⟨fun _ _ => one_le_pow₀ (by norm_num), by linarith, ?_, ?_, size⟩
  · exact fun _ _ _ hn => c.support (Cutoff.active hn).1
  intro i hi n hn
  have h := c.support (Cutoff.active hn).1
  have np : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) h.1
  refine (c.packet_bound (f i) (k i) n).trans ?_
  rcases kind i hi with e|e|e
  · rw [e]; linarith [cutMu_le_one U n]
  · have nz : n ≠ 0 := by exact_mod_cast np.ne'
    rw [e, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne nz]
    norm_num; linarith
  · rw [e, ArithmeticFunction.log_apply, abs_of_nonneg (log_natCast_nonneg n)]
    have t := log_le_log np (h.2.trans (mul_le_mul_of_nonneg_left (bound i hi)
      (by norm_num : (0:ℝ) ≤ 2)))
    rw [log_mul (by norm_num) (by have xp := a.scale; positivity), log_pow] at t
    push_cast at t
    linarith [log_two_lt_d9]

/-- A nonzero layer cannot put a truncated Möbius factor into the long case. -/
theorem mu_is_short {q J : ℕ} {X A : ℝ} (a : LogBudget X A)
    {z : Sample q} (nz : (c.packet (cutMu ⌊(3*X)^(1/5:ℝ)⌋₊) j).eval z ≠ 0) :
    ((2:ℝ)^j)^2 ≤ A*((q:ℝ)*J+X^(2/5:ℝ)) := by
  have xp : 0 < X := by linarith [a.scale]
  let p := c.packet (cutMu ⌊(3*X)^(1/5:ℝ)⌋₊) j
  have ne : p.I.Nonempty := by
    by_contra h
    have e := not_nonempty_iff_eq_empty.mp h
    apply nz
    change p.eval z = 0
    simp [Poly.eval,e]
  obtain ⟨n,hn⟩ := ne
  have t := Cutoff.mu_small hn
  have b : (2:ℝ)^j ≤ 2*(3*X)^(1/5:ℝ) :=
    t.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  have ab : 12 ≤ A := by linarith [a.big]
  calc
    _ ≤ (2*(3*X)^(1/5:ℝ))^2 := pow_le_pow_left₀ (by positivity) b 2
    _ = 4*(3:ℝ)^(2/5:ℝ)*X^(2/5:ℝ) := by
      rw [mul_pow, ← rpow_mul_natCast (by positivity)]
      norm_num
      rw [mul_rpow (by norm_num) xp.le]
      ring
    _ ≤ 12*X^(2/5:ℝ) := by
      have r : (3:ℝ)^(2/5:ℝ) ≤ 3 := by
        simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
          (by norm_num : (2/5:ℝ) ≤ 1)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := mul_le_mul ab (le_add_of_nonneg_left (by positivity)) (by positivity) (by linarith)

end
end GoldbachReview
