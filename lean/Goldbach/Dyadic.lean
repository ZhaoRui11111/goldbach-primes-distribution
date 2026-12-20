import JointPolynomial


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open scoped Classical
noncomputable section

variable {q : ℕ} {I : Finset ℕ} {M : ℝ}

/-- M is an actual upper bound for the support, including any fixed dilation. -/
structure Support (q : ℕ) (I : Finset ℕ) (M : ℝ) : Prop where
  pos : 0 < M
  bound : ∀ n ∈ I, 0 < n ∧ (n : ℝ) ≤ M ∧ n.Coprime q
  width : ∀ n ∈ I, ∀ m ∈ I, |Real.log ((n : ℝ)/m)| ≤ 16

def reducePair (z : ℕ × ℕ) : ℕ × ℕ :=
  (z.1 / z.1.gcd z.2, z.2 / z.1.gcd z.2)

def residue (q : ℕ) (z : ℕ × ℕ) : ZMod q := (z.1 : ZMod q) * (z.2 : ZMod q)⁻¹
def height (r : ℕ × ℕ) := max r.1 r.2
def key (r : ℕ × ℕ) := (Nat.log 2 (height r), decide (0 ≤ angle r))
def shells (M : ℝ) := range (Nat.log 2 ⌊M⌋₊ + 1) ×ˢ (univ : Finset Bool)
def edge (M : ℝ) (d : ℕ × Bool) : ℝ := min M (2 * (2 : ℝ)^d.1)
def groupRatios (I : Finset ℕ) (d : ℕ × Bool) :=
  ((I ×ˢ I).filter fun z => key (reducePair z) = d).image reducePair

structure Reduced (q : ℕ) (M : ℝ) (r : ℕ × ℕ) : Prop where
  pos1 : 0 < r.1
  pos2 : 0 < r.2
  cop : r.1.Coprime r.2
  size : (height r : ℝ) ≤ M
  res : (r.1 : ZMod q) = residue q r * r.2
  small : |angle r| ≤ 1/2

lemma reductions (z : ℕ × ℕ) :
    (reducePair z).1 * z.1.gcd z.2 = z.1 ∧ (reducePair z).2 * z.1.gcd z.2 = z.2 :=
  ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left ..), Nat.div_mul_cancel (Nat.gcd_dvd_right ..)⟩

lemma reduceCross (z : ℕ × ℕ) : z.1*(reducePair z).2 = z.2*(reducePair z).1 := by
  obtain ⟨a,b⟩ := reductions z
  calc
    _ = (reducePair z).1 * z.1.gcd z.2 * (reducePair z).2 := by rw [a]
    _ = _ := by
      calc
        _ = (reducePair z).2 * z.1.gcd z.2 * (reducePair z).1 := by ring
        _ = _ := by rw [b]

lemma Support.reduce (S : Support q I M) {z : ℕ × ℕ} (hz : z ∈ I ×ˢ I) :
    Reduced q M (reducePair z) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  obtain ⟨p,hp,_⟩ := S.bound _ h₁
  obtain ⟨t,ht,ct⟩ := S.bound _ h₂
  have g := Nat.gcd_pos_of_pos_left z.2 p
  have a : 0 < (reducePair z).1 := Nat.div_pos (Nat.gcd_le_left _ p) g
  have b : 0 < (reducePair z).2 := Nat.div_pos (Nat.gcd_le_right _ t) g
  refine ⟨a, b, Nat.coprime_div_gcd_div_gcd g, ?_, ?_, ?_⟩
  · simp only [height, reducePair, Nat.cast_max]
    exact max_le (le_trans (Nat.cast_le.mpr (Nat.div_le_self _ _)) hp)
      (le_trans (Nat.cast_le.mpr (Nat.div_le_self _ _)) ht)
  · have c : (reducePair z).2.Coprime q := ct.of_dvd_left ⟨_, (reductions z).2.symm⟩
    rw [residue, mul_assoc, mul_comm _ ((reducePair z).2 : ZMod q),
      ZMod.coe_mul_inv_eq_one _ c, mul_one]
  · have br : 0 < ((reducePair z).2 : ℝ) := by exact_mod_cast b
    have tr : 0 < (z.2 : ℝ) := by exact_mod_cast t
    have e : ((reducePair z).1 : ℝ) / (reducePair z).2 = (z.1 : ℝ) / z.2 := by
      rw [div_eq_div_iff br.ne' tr.ne', mul_comm]
      exact_mod_cast (reduceCross z).symm
    rw [angle, e, abs_div, abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith [S.width _ h₁ _ h₂]

lemma Support.group {d : ℕ × Bool} (S : Support q I M) {r : ℕ × ℕ}
    (hr : r ∈ groupRatios I d) : Reduced q M r ∧ key r = d := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  exact ⟨S.reduce (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

lemma Support.cover (S : Support q I M) :
    Cover I (shells M) (groupRatios I) (residue q) reducePair (key ∘ reducePair) (edge M) M := by
  refine ⟨?_, ?_, fun z _ => reduceCross z, ?_, ?_, ?_, fun _ _ => min_le_left ..⟩
  · intro n hn
    obtain ⟨p,h,c⟩ := S.bound n hn
    exact ⟨p,h,(ZMod.isUnit_iff_coprime n q).mpr c⟩
  · intro z hz
    refine ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_univ _⟩,
      mem_image.mpr ⟨z, mem_filter.mpr ⟨hz,rfl⟩,rfl⟩⟩
    exact Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (Nat.le_floor (S.reduce hz).size))
  · intro z hz
    obtain ⟨a,b⟩ := reductions z
    have ac := congrArg (Nat.cast : ℕ → ZMod q) a
    have bc := congrArg (Nat.cast : ℕ → ZMod q) b
    rw [Nat.cast_mul, (S.reduce hz).res, mul_assoc] at ac
    rw [Nat.cast_mul] at bc
    rw [bc] at ac
    exact ac.symm
  · intro d _
    refine ⟨lt_min S.pos (by positivity), ?_, fun _ h => (S.group h).1.cop,
      fun _ h => (S.group h).1.res, ?_⟩
    · intro r hr
      obtain ⟨h, rfl⟩ := S.group hr
      have t : (height r : ℝ) ≤ edge M (key r) := by
        refine le_min h.size ?_
        change (height r : ℝ) ≤ 2 * (2:ℝ)^Nat.log 2 (height r)
        have l := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (height r)
        rw [pow_succ', Nat.mul_comm] at l
        rw [mul_comm]
        exact_mod_cast l.le
      rw [height, Nat.cast_max] at t
      exact ⟨h.pos1, h.pos2, (max_le_iff.mp t).1, (max_le_iff.mp t).2⟩
    · intro r hr w hw
      obtain ⟨h,e⟩ := S.group hr
      obtain ⟨g,f⟩ := S.group hw
      have sg : decide (0 ≤ angle r) = decide (0 ≤ angle w) := congrArg Prod.snd (e.trans f.symm)
      have hr' := abs_le.mp h.small
      have hw' := abs_le.mp g.small
      by_cases a : 0 ≤ angle r <;> by_cases b : 0 ≤ angle w <;>
        simp [a,b] at sg <;> apply abs_le.mpr <;> constructor <;> linarith
  · intro d _ r hr
    obtain ⟨h,rfl⟩ := S.group hr
    have hp : 0 < height r := h.pos1.trans_le (le_max_left ..)
    refine le_trans (min_le_right ..) ?_
    change 2 * (2 : ℝ)^Nat.log 2 (height r) ≤ 2 * (height r : ℝ)
    gcongr
    exact_mod_cast Nat.pow_log_le_self 2 hp.ne'

end
end GoldbachReview
