import ArcFourthBand

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open Real LixiangAnalyticNumberTheory.SieveMethods
variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {X F A η : ℝ}

def fixedSources (Q : ℕ) : Finset Source :=
  (Icc 1 Q).sigma fun q => (univ : Finset (DirichletCharacter ℂ q)).filter
    (fun χ => χ.IsPrimitive)

lemma fixedSources_mem {Q : ℕ} {z : Source} :
    z ∈ fixedSources Q ↔ (1 ≤ z.1 ∧ z.1 ≤ Q) ∧ z.2.IsPrimitive := by
  simp only [fixedSources,mem_sigma,mem_Icc,mem_filter,mem_univ,true_and]

def twistHeight (a : ℕ → ℂ) (j : ℤ) (n : ℕ) := a n * e (log n / 32 * j)

lemma twistHeight_mass (a : ℕ → ℂ) (j : ℤ) (N : ℕ) :
    lineMass (twistHeight a j) N = lineMass a N := by
  simp only [lineMass,twistHeight,norm_mul,norm_e,mul_one]

lemma twistHeight_zero (a : ℕ → ℂ) (j : ℤ) (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    arithSample (twistHeight a j) N χ 0 = arithSample a N χ j := by
  refine sum_congr rfl fun n _ => ?_
  simp only [twistHeight,Int.cast_zero,mul_zero,e_zero,mul_one]
  ring

theorem fixed_conductors (hs : s.card ≤ 10) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (Q : ℕ) (j : ℤ) :
    (∑ z ∈ fixedSources Q, ‖sourceEval s k f c (z,j)‖^2) ≤
    sieveConst * ((lastIndex s k:ℝ)+Q^2) * lineMass (commonCoeffs s k f c) (lastIndex s k) := by
  let a := commonCoeffs s k f c
  let N := lastIndex s k
  have band (n : ℕ) (hn : n ∈ Icc 1 N) (nz : twistHeight a j n ≠ 0) :
      |log (volumeScale s k)-log n| ≤ 10*log 2 := by
    have h : a n ≠ 0 := left_ne_zero_of_mul nz
    rw [abs_sub_comm]
    exact box_log (c:=c) (f:=f) hs (mem_Icc.mp hn).1 (by simpa [a,commonCoeffs] using h)
  have b := conductor_sieve (twistHeight a j) Q le_rfl band
  rw [twistHeight_mass,Nat.cast_one,mul_one] at b
  refine le_trans ?_ b
  rw [fixedSources,sum_sigma,allConductors]
  refine sum_le_sum fun q _ => sum_le_sum fun χ _ => ?_
  refine le_trans ?_ (single_le_sum (f:=fun i => ‖arithSample (twistHeight a j) N χ i‖^2)
    (fun _ _ => sq_nonneg _) (show (0:ℤ) ∈ Icc (-(1:ℕ):ℤ) (1:ℕ) by simp))
  rw [twistHeight_zero,sourceEval,← box_transform (N:=N) _ (Nat.le_ceil _),sampleTransform,
    weightedSum_apply,arithSample]
  simp only [a,commonCoeffs,phase,wave,ch,mul_assoc]
  exact le_rfl

def fixedLoss (X : ℝ) := sieveConst * (8388608+1) * 8388608 * meanLoss X

/-- A uniform single-height coefficient bound. The integer j can lie
    arbitrarily far outside the low-frequency window. -/
theorem fixed_source_mass (hs : s.card ≤ 10) (act : Active s k X η)
    (a : LogBudget X A) (ax : A ≤ X) (x : 8388608 ≤ X) (fp : 1 ≤ F)
    (kind : ∀ i ∈ s, InputKind (muCut X) (f i)) (c : Cutoff) (j : ℤ) :
    (∑ z ∈ fixedSources (maxSource X F), ‖sourceCoeff s k f c X (z,j)‖^2) ≤ fixedLoss X := by
  have xp : 0 < X := by linarith
  have h : (maxSource X F:ℝ) ≤ X^(1/2:ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) fp).trans (from_window a.scale fp le_rfl)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  rw [← sqrt_eq_rpow,sq_sqrt xp.le] at hsq
  have u := add_le_add (active_last hs act xp) hsq
  have m := active_common_mass hs act a ax x kind c
  have sp := sieveConst_pos
  simp only [sourceCoeff_norm xp,div_pow,← sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (fixed_conductors hs k f c _ j).trans ?_
  have mp : 0 ≤ lineMass (commonCoeffs s k f c) (lastIndex s k) := by
    unfold lineMass; positivity
  exact (mul_le_mul (mul_le_mul_of_nonneg_left u sp.le) m mp
    (by positivity)).trans_eq (by unfold fixedLoss; ring)

end
end GoldbachReview
