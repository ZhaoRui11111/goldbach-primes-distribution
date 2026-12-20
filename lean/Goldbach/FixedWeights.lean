import AdjacentBounds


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


open scoped ArithmeticFunction.zeta
variable {c : Cutoff} {a d b g : ℝ → ℂ} {D E : ℝ}

lemma contDeriv (h : ContDiff ℝ ∞ a) :
    (∀ x, HasDerivAt a (deriv a x) x) ∧ ContDiff ℝ ∞ (deriv a) ∧
    ∃ D : ℝ, ∀ x ∈ wideRange, ‖a x‖ ≤ D := by
  obtain ⟨p,q⟩ := contDiff_infty_iff_deriv.mp h
  exact ⟨fun x => (p x).hasDerivAt,q,
    isCompact_Icc.exists_bound_of_continuousOn h.continuous.continuousOn⟩

theorem smooth4_exists (h : ContDiff ℝ ∞ a) (z : onOuter a) :
    ∃ D : ℝ, 1 ≤ D ∧ Nonempty (Smooth4 a D) := by
  obtain ⟨p,q,A,b₀⟩ := contDeriv h
  obtain ⟨p₁,q₁,B,b₁⟩ := contDeriv q
  obtain ⟨p₂,q₂,C,b₂⟩ := contDeriv q₁
  obtain ⟨p₃,q₃,D,b₃⟩ := contDeriv q₂
  obtain ⟨_,_,E,b₄⟩ := contDeriv q₃
  let R := max 1 (max A (max B (max C (max D E))))
  refine ⟨R,le_max_left _ _,⟨⟨_,_,_,_,⟨p,?_⟩,⟨p₁,?_⟩,⟨p₂,?_⟩,⟨p₃,?_⟩,?_,z⟩⟩⟩
  all_goals intro x hx; unfold R
  · exact (b₀ x hx).trans (by simp)
  · exact (b₁ x hx).trans (by simp)
  · exact (b₂ x hx).trans (by simp)
  · exact (b₃ x hx).trans (by simp)
  · exact (b₄ x hx).trans (by simp)

def combineWeight (u : ℝ) (a b : ℝ → ℂ) (x : ℝ) := (u:ℂ)*a x + b x

lemma combine_bound {u : ℝ} (up : 0 ≤ u) {x : ℝ} (h : ‖a x‖ ≤ D) (v : ‖b x‖ ≤ E) :
    ‖combineWeight u a b x‖ ≤ u*D+E := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg up]
  exact add_le_add (mul_le_mul_of_nonneg_left h up) v

lemma StepBound.combine {u : ℝ} (up : 0 ≤ u) (h : StepBound a d D) (v : StepBound b g E) :
    StepBound (combineWeight u a b) (combineWeight u d g) (u*D+E) :=
  ⟨fun x => ((h.der x).const_mul (u:ℂ)).add (v.der x),
    fun x hx => combine_bound up (h.bound x hx) (v.bound x hx)⟩

def Smooth4.combine {u : ℝ} (up : 0 ≤ u) (w : Smooth4 a D) (v : Smooth4 b E) :
    Smooth4 (combineWeight u a b) (u*D+E) :=
  ⟨_,_,_,_,w.d₀.combine up v.d₀,w.d₁.combine up v.d₁,w.d₂.combine up v.d₂,
    w.d₃.combine up v.d₃,fun x hx => combine_bound up (w.last x hx) (v.last x hx),
    fun x hx => by rw [combineWeight,w.support x hx,v.support x hx,mul_zero,add_zero]⟩

lemma fixedSmooth (hc : ContDiff ℝ ∞ c.g) (f : ArithmeticFunction ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ Nonempty (Smooth4 (bump c 0 f) D) := by
  apply smooth4_exists _ (bump_zero _ _ _)
  have h := profile_smooth (q:=1) (k:=0) (f:=f) (j:=0) hc
  have e : bump c 0 f = profile 1 c 0 f 0 := by
    funext x
    simp only [bump,profile,Nat.cast_one,one_mul,Int.cast_zero,mul_zero,e_zero,mul_one,pow_zero]
  rw [e]
  exact h

lemma weight_scale (c : Cutoff) (k : ℕ) (x : ℝ) :
    smoothWeight c k (2^k*x) = smoothWeight c 0 x := by
  unfold smoothWeight
  rw [mul_div_cancel_left₀ _ (by positivity),pow_zero,div_one,div_one]
  congr 2
  field_simp

lemma amplitude_zeta (x : ℝ) : amplitude (ζ : ArithmeticFunction ℝ) x = 1 := by
  have ne : (ζ : ArithmeticFunction ℝ) ≠ ArithmeticFunction.log := by
    intro e
    have v := DFunLike.congr_fun e 1
    rw [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne one_ne_zero,
      ArithmeticFunction.log_apply] at v
    norm_num at v
  simp [amplitude,ne]

lemma bump_zeta (c : Cutoff) (k : ℕ) :
    bump c k (ζ : ArithmeticFunction ℝ) = bump c 0 (ζ : ArithmeticFunction ℝ) := by
  funext x
  simp only [bump,weight_scale,amplitude_zeta,pow_zero,one_mul]

lemma bump_log (c : Cutoff) (k : ℕ) :
    bump c k ArithmeticFunction.log =
      combineWeight (log (2^k:ℝ)) (bump c 0 (ζ : ArithmeticFunction ℝ))
        (bump c 0 ArithmeticFunction.log) := by
  funext x
  by_cases nz : x = 0
  · have h : x ≤ 1/2 ∨ 2 ≤ x := Or.inl (by rw [nz]; norm_num)
    rw [combineWeight,bump_zero _ _ _ _ h,bump_zero _ _ _ _ h,bump_zero _ _ _ _ h,
      mul_zero,add_zero]
  simp only [combineWeight,bump,weight_scale,amplitude_zeta,pow_zero,one_mul]
  simp only [amplitude,ite_true,log_mul (by positivity : (2:ℝ)^k ≠ 0) nz]
  push_cast
  ring

/-- The implied constant is chosen before the dyadic index. It only depends
    on the fixed cutoff and the two normalized profiles. -/
theorem uniformWeights (hc : ContDiff ℝ ∞ c.g) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ k : ℕ, ∀ f : ArithmeticFunction ℝ,
      (f = (ζ : ArithmeticFunction ℝ) ∨ f = ArithmeticFunction.log) →
      ∃ R : ℝ, R ≤ D*(1+log (2^k:ℝ)) ∧ Nonempty (Smooth4 (bump c k f) R) := by
  obtain ⟨A,ap,⟨u⟩⟩ := fixedSmooth hc ζ
  obtain ⟨B,bp,⟨v⟩⟩ := fixedSmooth hc ArithmeticFunction.log
  refine ⟨A+B,by linarith,?_⟩
  intro k f kind
  have p := log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k))
  rcases kind with rfl|rfl
  · rw [bump_zeta]
    exact ⟨A,by nlinarith,⟨u⟩⟩
  · rw [bump_log]
    exact ⟨_,by nlinarith,⟨u.combine p v⟩⟩

end
end GoldbachReview
