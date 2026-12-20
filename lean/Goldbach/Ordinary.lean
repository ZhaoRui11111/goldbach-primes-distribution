import Dyadic


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open scoped Classical ComplexConjugate
open LixiangAnalyticNumberTheory.SieveMethods
noncomputable section

/-- Finite duality with no conjugation convention imposed on the matrix. -/
theorem transposeSampling {α β : Type*} {I : Finset α} {W : Finset β}
    {t : α → β → ℂ} {B : ℝ} (hb : 0 ≤ B) (h : Sampling I t W B) (c : α → ℂ) :
    (∑ z ∈ W, ‖∑ i ∈ I, c i * t i z‖^2) ≤ B * ∑ i ∈ I, ‖c i‖^2 := by
  let A z := ∑ i ∈ I, c i * t i z
  let F i := ∑ z ∈ W, conj (A z) * t i z
  let U := ∑ z ∈ W, ‖A z‖^2
  have uz : 0 ≤ U := by unfold U; positivity
  have mass : (U : ℂ) = ∑ i ∈ I, c i * F i := by
    simp only [U, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', F, mul_sum]
    rw [sum_comm (s := I)]
    refine sum_congr rfl fun z _ => ?_
    rw [show A z = ∑ i ∈ I, c i * t i z from rfl, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have maj : U ≤ ∑ i ∈ I, ‖c i‖ * ‖F i‖ := by
    have h' := norm_sum_le I (fun i => c i * F i)
    rw [← mass, Complex.norm_real, Real.norm_of_nonneg uz] at h'
    simpa only [norm_mul] using h'
  have hF : (∑ i ∈ I, ‖F i‖^2) ≤ B * U := by
    simpa only [F, U, Complex.norm_conj] using h (fun z => conj (A z))
  change U ≤ _
  rcases uz.eq_or_lt with e|p
  · rw [← e]; positivity
  apply (mul_le_mul_iff_left₀ p).mp
  calc
    _ = U^2 := by ring
    _ ≤ _ := (sq_le_sq₀ uz (by positivity)).mpr maj
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq I (fun i => ‖c i‖) (fun i => ‖F i‖)
    _ ≤ (∑ i ∈ I, ‖c i‖^2) * (B * U) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = _ := by ring

variable {q : ℕ} [NeZero q] {I : Finset ℕ} {M : ℝ}
  {W : Finset (Sample q)} {J : ℕ}

lemma Support.directed (S : Support q I M) {n m : ℕ} (hn : n ∈ I) (hm : m ∈ I)
    (same : (n : ZMod q) = (m : ZMod q)) (gt : m < n) :
    (1 + 32*M/q)⁻¹ ≤ Real.log n/32 - Real.log m/32 := by
  have dvd : q ∣ n - m := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub gt.le, same, sub_self]
  have gap : (q:ℝ) + m ≤ n := by
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) dvd
    exact_mod_cast (show q + m ≤ n by omega)
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have np : 0 < (n:ℝ) := by exact_mod_cast (S.bound n hn).1
  have mp : 0 < (m:ℝ) := by exact_mod_cast (S.bound m hm).1
  have l := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/n by positivity)
  rw [Real.log_div mp.ne' np.ne'] at l
  have a : (1 + 32*M/q)⁻¹ ≤ (1 - (m:ℝ)/n)/32 := by
    have p := S.pos
    calc
      _ ≤ (q:ℝ)/n/32 := by field_simp; linarith [(S.bound n hn).2.1]
      _ ≤ _ := by field_simp; linarith
  linarith

theorem Support.spaced (S : Support q I M) (r : ZMod q) :
    WellSpacedModOne (I.filter fun n : ℕ => (n : ZMod q) = r) (fun n : ℕ => Real.log n/32)
      (1 + 32*M/q)⁻¹ := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have p := S.pos
  refine ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro n hn m hm ne
  obtain ⟨hn',en⟩ := mem_filter.mp hn
  obtain ⟨hm',em⟩ := mem_filter.mp hm
  have np : 0 < (n:ℝ) := by exact_mod_cast (S.bound n hn').1
  have mp : 0 < (m:ℝ) := by exact_mod_cast (S.bound m hm').1
  have narrow : |Real.log n/32 - Real.log m/32| ≤ 1/2 := by
    have h := S.width n hn' m hm'
    rw [Real.log_div np.ne' mp.ne'] at h
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith
  rw [distToInt_eq_abs_of_abs_le_half narrow]
  rcases lt_or_gt_of_ne ne with a|a
  · rw [abs_sub_comm]
    exact (S.directed hm' hn' (em.trans en.symm) a).trans (le_abs_self _)
  · exact (S.directed hn' hm' (en.trans em.symm) a).trans (le_abs_self _)

/-- First inequality of (6) for a fixed modulus, including arbitrary subsets
    of the character-height samples. The support has log width at most 16. -/
theorem ordinarySampling (S : Support q I M) (hj : 1 ≤ J) (hw : Heights W J) (c : ℕ → ℂ) :
    (∑ z ∈ W, ‖∑ n ∈ I, c n * phase q n z‖^2) ≤
      32 * ((q:ℝ)*J+M) * ∑ n ∈ I, ‖c n‖^2 := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have p := S.pos
  have j1 : (1 : ℝ) ≤ J := by exact_mod_cast hj
  refine transposeSampling (by positivity) ?_ c
  intro b
  refine (mixedSampling I (fun n : ℕ => (n : ZMod q)) (fun n : ℕ => Real.log n/32) hw S.spaced b).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [inv_inv]
  have tq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  calc
    _ ≤ (2*(J:ℝ)+(1+32*M/q))*q := by gcongr
    _ = (2*(J:ℝ)+1)*q + 32*M := by field_simp; ring
    _ ≤ _ := by nlinarith

end
end GoldbachReview
