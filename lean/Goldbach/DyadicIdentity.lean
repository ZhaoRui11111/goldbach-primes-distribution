import PrimeIdentity
import LayerEndpoints


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- The algebraic partition only uses the two plateaux. -/
structure Cutoff where
  g : ℝ → ℝ
  low : ∀ x ≤ 1, g x = 1
  high : ∀ x, 2 ≤ x → g x = 0
  bounds : ∀ x, 0 ≤ g x ∧ g x ≤ 1

def Cutoff.weight (c : Cutoff) (j n : ℕ) :=
  c.g (n / (2:ℝ)^j) - c.g (2*n / (2:ℝ)^j)

lemma Cutoff.telescope (c : Cutoff) (j n : ℕ) :
    (∑ k ∈ range (j+1), c.weight k n) = c.g (n/(2:ℝ)^j) - c.g (2*n) := by
  induction j with
  | zero => simp [Cutoff.weight]
  | succ j ih =>
    have e : 2*n/(2:ℝ)^(j+1) = n/(2:ℝ)^j := by rw [pow_succ]; field_simp
    rw [sum_range_succ, ih, Cutoff.weight, e]
    ring

lemma Cutoff.support (c : Cutoff) {j n : ℕ} (h : c.weight j n ≠ 0) :
    (2:ℝ)^j/2 ≤ n ∧ (n:ℝ) ≤ 2*2^j := by
  have p : (0:ℝ) < 2^j := by positivity
  constructor
  · by_contra! t
    apply h
    rw [Cutoff.weight, c.low _ ((div_le_iff₀ p).mpr (by linarith)),
      c.low _ ((div_le_iff₀ p).mpr (by linarith)), sub_self]
  · by_contra! t
    apply h
    rw [Cutoff.weight, c.high _ ((le_div_iff₀ p).mpr (by linarith)),
      c.high _ ((le_div_iff₀ p).mpr (by linarith)), sub_self]

lemma Cutoff.abs_le (c : Cutoff) (j n : ℕ) : |c.weight j n| ≤ 1 := by
  unfold weight
  obtain ⟨a,b⟩ := c.bounds (n/(2:ℝ)^j)
  obtain ⟨d,e⟩ := c.bounds (2*n/(2:ℝ)^j)
  exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩

def Cutoff.piece (c : Cutoff) (f : ArithmeticFunction ℝ) (j : ℕ) :
    ArithmeticFunction ℝ := ⟨fun n => c.weight j n * f n, by simp⟩

def Cutoff.total (c : Cutoff) (L : ℕ) (f : ArithmeticFunction ℝ) :=
  ∑ j ∈ range (L+1), c.piece f j

def Below (L : ℕ) (f g : ArithmeticFunction ℝ) := ∀ n ≤ 2^L, f n = g n

lemma Cutoff.recover (c : Cutoff) (L : ℕ) (f : ArithmeticFunction ℝ) :
    Below L (c.total L f) f := by
  intro n hn
  by_cases z : n = 0
  · simp [z]
  have u : (n:ℝ) ≤ 2^L := by exact_mod_cast hn
  have v : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [Cutoff.total, _root_.sum_apply]
  change (∑ i ∈ range (L+1), c.weight i n * f n) = _
  rw [← sum_mul, c.telescope, c.low _ ((div_le_iff₀ (by positivity)).mpr (by simpa using u)),
    c.high _ (by linarith), sub_zero, one_mul]

variable {L : ℕ} {f g a b : ArithmeticFunction ℝ}
lemma Below.times (h : Below L f g) (k : Below L a b) : Below L (f*a) (g*b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨e,p⟩ := Nat.mem_divisorsAntidiagonal.mp hz
  have x : z.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero p) ⟨z.2,e.symm⟩
  have y : z.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero p) ⟨z.1,e.symm.trans (Nat.mul_comm ..)⟩
  rw [h _ (x.trans hn), k _ (y.trans hn)]

lemma Below.plus (h : Below L f g) (k : Below L a b) : Below L (f+a) (g+b) :=
  fun n hn => congrArg₂ (· + ·) (h n hn) (k n hn)
lemma Below.minus (h : Below L f g) (k : Below L a b) : Below L (f-a) (g-b) :=
  fun n hn => congrArg₂ (· - ·) (h n hn) (k n hn)
lemma Below.self (L : ℕ) (a : ArithmeticFunction ℝ) : Below L a a := fun _ _ => rfl

lemma Below.power (h : Below L f g) (k : ℕ) : Below L (f^k) (g^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact Below.self _ _
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.times h

def Cutoff.expansion (c : Cutoff) (L U : ℕ) : ArithmeticFunction ℝ :=
  let m := c.total L (cutMu U)
  let z := c.total L (ζ : ArithmeticFunction ℝ)
  (5*m - 10*m^2*z + 10*m^3*z^2 - 5*m^4*z^3 + m^5*z^4) * c.total L ArithmeticFunction.log

theorem Cutoff.dyadicIdentity (c : Cutoff) {X : ℝ} (hx : 0 < X) {n : ℕ}
    (hn : (n:ℝ) ≤ 3*X) (hl : 3*X ≤ (2:ℝ)^L) :
    ArithmeticFunction.vonMangoldt n = c.expansion L ⌊(3*X)^(1/5:ℝ)⌋₊ n := by
  let U := ⌊(3*X)^(1/5:ℝ)⌋₊
  have m := c.recover L (cutMu U)
  have z := c.recover L (ζ : ArithmeticFunction ℝ)
  have t₁ := (Below.self L 5).times m
  have t₂ := ((Below.self L 10).times (m.power 2)).times z
  have t₃ := ((Below.self L 10).times (m.power 3)).times (z.power 2)
  have t₄ := ((Below.self L 5).times (m.power 4)).times (z.power 3)
  have t₅ := (m.power 5).times (z.power 4)
  have e : Below L (c.expansion L U) (fiveTerms U) :=
    ((((t₁.minus t₂).plus t₃).minus t₄).plus t₅).times (c.recover L ArithmeticFunction.log)
  exact (heathBrownFive hx hn).trans (e n (by exact_mod_cast hn.trans hl)).symm

end
end GoldbachReview
