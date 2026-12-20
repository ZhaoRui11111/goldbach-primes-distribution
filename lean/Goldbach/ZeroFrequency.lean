import FixedWeights


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open MeasureTheory


variable {a d b : ℝ → ℂ} {D : ℝ}

def mellinStep (a d : ℝ → ℂ) (x : ℝ) := a x + (x:ℂ)*d x
def mellinSlope (d b : ℝ → ℂ) (x : ℝ) := d x + (d x + (x:ℂ)*b x)

lemma Weight.mellin (w : Weight a d) (v : Weight d b) :
    Weight (mellinStep a d) (mellinSlope d b) := by
  constructor
  · intro x hx
    have h := (w.slope x hx).add ((hasDerivAt_id' x).ofReal_comp.mul (v.slope x hx))
    simpa only [mellinStep,mellinSlope,Complex.ofReal_one,one_mul] using! h
  · exact w.cont.add (w.cont.add (Complex.continuous_ofReal.continuousOn.mul v.cont))

lemma Weight.mellin_ibp (w : Weight a d) (z : Vanish a) (j : ℤ) :
    oscIntegral (mellinStep a d) j 0 = -freq ((j:ℝ)/32) * oscIntegral a j 0 := by
  let g (x : ℝ) := (x:ℂ)*a x
  have t : Weight g (mellinStep a d) := by
    constructor
    · intro x hx
      simpa only [g,mellinStep,Complex.ofReal_one,one_mul] using!
        (hasDerivAt_id' x).ofReal_comp.mul (w.slope x hx)
    · exact w.continuous.add (Complex.continuous_ofReal.continuousOn.mul w.cont)
  have vz : Vanish g :=
    ⟨by unfold g; rw [z.left,mul_zero],by unfold g; rw [z.right,mul_zero]⟩
  have h := transfer_ibp j 0 t vz
  rw [show freq 0 = 0 by simp [freq],zero_mul] at h
  rw [neg_mul,eq_neg_iff_add_eq_zero]
  refine Eq.trans ?_ h
  have c : ContinuousOn (tone j 0) compactRange :=
    (tone_continuous j 0).mono fun _ h => range_pos h
  have it : IntervalIntegrable (fun x => mellinStep a d x * tone j 0 x) volume (1/2:ℝ) 4 := by
    apply ContinuousOn.intervalIntegrable
    rw [compact_eq]
    exact t.cont.mul c
  unfold oscIntegral
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add it ((w.integrable j 0).const_mul _)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [compact_eq] at hx
  have xp := range_pos hx
  have nz : (x:ℂ) ≠ 0 := by exact_mod_cast xp.ne'
  simp only [transfer,g,logSlope,argD,freq]
  push_cast
  field_simp
  ring

lemma zero_plain (dp : 0 ≤ D) (w : ∀ x ∈ compactRange, ‖a x‖ ≤ D) (j : ℤ) :
    ‖oscIntegral a j 0‖ ≤ 4*D := by
  have r := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/2:ℝ)) (b:=4)
    (f:=fun x => a x * tone j 0 x) (C:=D) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at hx
      rw [norm_mul,tone_unit,mul_one]
      exact w x ⟨hx.1.le,hx.2⟩)
  exact r.trans (by norm_num; linarith)

theorem Smooth3.zero_decay (w : Smooth3 a D) (j : ℤ) :
    ‖oscIntegral a j 0‖ ≤ 262144*D/(1+|(j:ℝ)|)^2 := by
  have dp := (norm_nonneg _).trans (w.bounds 4 (by constructor <;> norm_num)).1
  have first := zero_plain dp (fun x hx => (w.bounds x hx).1) j
  have m := w.w.mellin w.w₁
  have vz : Vanish (mellinStep a w.d) :=
    ⟨by rw [mellinStep,w.z.left,w.z₁.left,mul_zero,add_zero],
     by rw [mellinStep,w.z.right,w.z₁.right,mul_zero,add_zero]⟩
  have h : ∀ x ∈ compactRange,
      ‖mellinStep (mellinStep a w.d) (mellinSlope w.d w.b) x‖ ≤ 29*D := by
    intro x hx
    obtain ⟨A,B,C,_⟩ := w.bounds x hx
    have xu : ‖(x:ℂ)‖ ≤ 4 := by rw [Complex.norm_real,Real.norm_of_nonneg (range_pos hx).le]; exact hx.2
    have aux {v : ℂ} {E : ℝ} (p : ‖v‖ ≤ E) : ‖(x:ℂ)*v‖ ≤ 4*E := by
      rw [norm_mul]
      exact mul_le_mul xu p (norm_nonneg _) (by norm_num)
    unfold mellinStep mellinSlope
    refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add A (aux B)))
      (aux ((norm_add_le ..).trans (add_le_add B
        ((norm_add_le ..).trans (add_le_add B (aux C))))))).trans_eq (by ring))
  have t := zero_plain (by positivity) h j
  rw [m.mellin_ibp vz,w.w.mellin_ibp w.z,norm_mul,norm_mul,norm_neg,←mul_assoc,←sq] at t
  have l := freq_norm ((j:ℝ)/32)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 32)] at l
  have up : (1+|(j:ℝ)|)^2 ≤ 2+2048*‖freq ((j:ℝ)/32)‖^2 := by
    nlinarith [sq_nonneg (1-|(j:ℝ)|),sq_le_sq₀ (abs_nonneg (j:ℝ))
      (show 0 ≤ 32*‖freq ((j:ℝ)/32)‖ by positivity) |>.mpr (by linarith)]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left up (norm_nonneg (oscIntegral a j 0)),first,t,dp]

/-- The Mellin main term is the actual zero Fourier mode. The sign s=0
    and m=n=1 specialize the same change of variables used off zero. -/
theorem zeroTerm_decay {q k : ℕ} [NeZero q] {c : Cutoff} {f : ArithmeticFunction ℝ}
    (hc : ContDiff ℝ ∞ c.g) (w : Smooth4 (bump c k f) D)
    (z : Sample q) (prim : (ch z).IsPrimitive) :
    ‖zeroTerm hc k f z‖ ≤ 2^k*(2097152*D)/(1+|(z.2:ℝ)|)^2 := by
  have dp := w.d₀.pos
  by_cases hq : q = 1
  · have m := twisted_base (q:=q) hc k f z.2 0 (n:=1) le_rfl
    simp only [twisted,linFreq,Int.cast_zero,Nat.cast_one,zero_mul,zero_div,log_one,
      e_zero,mul_one] at m
    have t := mode_bound (F:=scaled q c hc k f z.2) prim 0
    rw [Int.cast_zero,m,norm_mul,scaleConst,norm_mul,norm_e,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),show (q:ℝ)=1 by exact_mod_cast hq,
      div_one,sqrt_one,one_mul] at t
    exact t.trans ((mul_le_mul_of_nonneg_left (w.lower.zero_decay z.2) (by positivity)).trans_eq
      (by ring))
  · rw [zeroTerm,zero_mode prim hq,norm_zero]
    positivity

end
end GoldbachReview
