import FrequencyBands


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

variable {q J U : ℕ} [NeZero q] {W : Finset (Sample q)}
  {M A L : ℝ} {F : Sample q → 𝓢(ℝ, ℂ)} {p : Poly}

def hLevel (j : ℤ) := Nat.log 2 (max 1 j.natAbs)

def hScale (j : ℤ) := 2^(hLevel j)

lemma hScale_range (j : ℤ) :
    hScale j ≤ max 1 j.natAbs ∧ max 1 j.natAbs < 2*hScale j := by
  have a : 1 ≤ max 1 j.natAbs := le_max_left ..
  exact ⟨Nat.pow_log_le_self 2 (by omega), by
    simpa only [pow_succ',hScale,hLevel] using
      Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (max 1 j.natAbs)⟩

def heightBand (W : Finset (Sample q)) (k : ℕ) := W.filter fun z => hLevel z.2 = k

omit [NeZero q] in
lemma band_heights (W : Finset (Sample q)) (k : ℕ) :
    Heights (heightBand W k) (2*2^k) := by
  intro z hz
  have l := (hScale_range z.2).2
  rw [hScale,(mem_filter.mp hz).2] at l
  omega

omit [NeZero q] in
lemma Heights.levels (hj : 1 ≤ J) (hw : Heights W J) :
    ∀ z ∈ W, hLevel z.2 ∈ Finset.range (Nat.log 2 J+1) := by
  intro z hz
  have h := hw z hz
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by omega : max 1 z.2.natAbs ≤ J)))

/-- The four analytic inputs are scalar estimates for the two signs.
    The function F z itself is the actual scaled Schwartz function. -/
structure Transform (p : Poly) (F : Sample q → 𝓢(ℝ, ℂ)) (W : Finset (Sample q))
    (J : ℕ) (M A L : ℝ) : Prop where
  logs : LogCost (q*J) A
  mp : 1 ≤ M
  hj : 1 ≤ J
  ht : Heights W J
  long : (q:ℝ)*J ≤ M^2
  lp : 0 ≤ L
  loss : L^4 ≤ A
  prim : ∀ z ∈ W, (ch z).IsPrimitive
  grid : ∀ z ∈ W, Grid q z.2 p (F z)
  osc : ∀ z ∈ W, ∀ s : ℤ, s = 1 ∨ s = -1 →
    Oscillation (F z) z.2 s q (hScale z.2) M L

omit [NeZero q] in
theorem Transform.side (a : Transform p F W J M A L) {k : ℕ}
    (hk : k ∈ range (Nat.log 2 J+1)) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Side (heightBand W k) F s (2^k) M A L := by
  have j := a.hj
  have t : k ≤ Nat.log 2 J := Nat.le_of_lt_succ (mem_range.mp hk)
  have l : 2^k ≤ J := (Nat.pow_le_pow_right (by decide : 0 < 2) t).trans
    (Nat.pow_log_le_self 2 (by omega))
  have h := Nat.mul_le_mul_left q l
  have g : (q:ℝ)*(↑(2^k:ℕ):ℝ) ≤ (q:ℝ)*J := by exact_mod_cast h
  refine ⟨a.logs.mono h,a.mp,Nat.one_le_pow _ _ (by decide),g.trans a.long,
    a.lp,a.loss,by omega,band_heights _ _,fun z hz => a.prim z (mem_filter.mp hz).1,?_⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  simpa only [hScale,h₂] using a.osc z h₁ s hs

theorem Transform.band (a : Transform p F W J M A L) {k : ℕ}
    (hk : k ∈ range (Nat.log 2 J+1)) :
    fourthMass (heightBand W k) (fun z => p.eval z - mode z (F z) 0) ≤
      4194304*A^8*M^2*((q:ℝ)*J) := by
  have pos := a.side hk (s:=1) (Or.inl rfl)
  have neg := a.side hk (s:=-1) (Or.inr rfl)
  have e (z : Sample q) (hz : z ∈ heightBand W k) :
      p.eval z - mode z (F z) 0 = sideSeries F 1 z + sideSeries F (-1) z := by
    have h := (mem_filter.mp hz).1
    simpa only [sideSeries,Nat.cast_add,Nat.cast_one,one_mul,neg_one_mul] using
      (a.grid z h).split (a.prim z h)
  unfold fourthMass
  rw [sum_congr rfl (fun z hz => congrArg (fun t : ℂ => ‖t‖^4) (e z hz))]
  refine (fourth_pair _ _ _ pos.fourth_bound neg.fourth_bound).trans ?_
  have u := a.hj
  have h : 2^k ≤ J := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_of_lt_succ (mem_range.mp hk))).trans (Nat.pow_log_le_self 2 (by omega))
  calc
    _ = 4194304*A^8*M^2*((q:ℝ)*↑(2^k:ℕ)) := by ring
    _ ≤ _ := by gcongr

/-- Fourth moment over all heights, after subtracting the zero mode.
    A only has to cover the indicated logarithms and L^4. -/
theorem longFourth (a : Transform p F W J M A L) :
    (∑ z ∈ W, ‖p.eval z - mode z (F z) 0‖^4) ≤
      4194304*A^9*M^2*((q:ℝ)*J) := by
  rw [← sum_fiberwise_of_maps_to (g := fun z => hLevel z.2) (Heights.levels a.hj a.ht)]
  refine (sum_le_sum fun k hk => a.band hk).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  have h := (a.logs.mono (show J ≤ q*J by simpa using Nat.mul_le_mul_right J qp)).levels
  exact (mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ 4194304*A^8*M^2*((q:ℝ)*J))).trans_eq (by ring)

end
end GoldbachReview
