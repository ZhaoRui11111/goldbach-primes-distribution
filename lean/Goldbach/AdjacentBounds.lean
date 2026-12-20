import ScalarBridge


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


def wideRange : Set ℝ := Set.Icc (1/4) 4

def onOuter (a : ℝ → ℂ) := ∀ x : ℝ, x ≤ 1/2 ∨ 2 ≤ x → a x = 0

structure StepBound (a d : ℝ → ℂ) (D : ℝ) : Prop where
  der : ∀ x, HasDerivAt a (d x) x
  bound : ∀ x ∈ wideRange, ‖a x‖ ≤ D

structure Smooth4 (a : ℝ → ℂ) (D : ℝ) where
  d : ℝ → ℂ
  b : ℝ → ℂ
  c : ℝ → ℂ
  t : ℝ → ℂ
  d₀ : StepBound a d D
  d₁ : StepBound d b D
  d₂ : StepBound b c D
  d₃ : StepBound c t D
  last : ∀ x ∈ wideRange, ‖t x‖ ≤ D
  support : onOuter a

variable {a d b : ℝ → ℂ} {D : ℝ} {n : ℕ}

lemma onOuter.derivative (z : onOuter a) (t : StepBound a d D) : onOuter d := by
  intro x h
  rcases h with l|r
  · exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic x)
      (t.der x).hasDerivWithinAt ((hasDerivWithinAt_const x (Set.Iic x) (0:ℂ)).congr
        (fun y hy => z y (Or.inl (le_trans hy l))) (z x (Or.inl l)))
  · exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici x)
      (t.der x).hasDerivWithinAt ((hasDerivWithinAt_const x (Set.Ici x) (0:ℂ)).congr
        (fun y hy => z y (Or.inr (le_trans r hy))) (z x (Or.inr r)))

lemma wide {x : ℝ} (hx : x ∈ compactRange) : x ∈ wideRange :=
  ⟨le_trans (by norm_num) hx.1,hx.2⟩

lemma StepBound.pos (w : StepBound a d D) : 0 ≤ D :=
  (norm_nonneg _).trans (w.bound 1 (by constructor <;> norm_num))

def adjJet (n l : ℕ) (a : ℝ → ℂ) (x : ℝ) :=
  ((adjRatio n:ℝ):ℂ)^l*a (adjRatio n * x) - a x

lemma StepBound.jet_der (w : StepBound a d D) (n l : ℕ) (x : ℝ) :
    HasDerivAt (adjJet n l a) (adjJet n (l+1) d x) x := by
  have h : HasDerivAt (fun y => adjRatio n * y) (adjRatio n) x := by
    simpa using (hasDerivAt_id' x).const_mul (adjRatio n)
  have u := (((w.der _).scomp x h).const_mul ((adjRatio n:ℂ)^l)).sub (w.der x)
  simpa only [adjJet,Function.comp_def,Complex.real_smul,pow_succ,mul_assoc] using! u

lemma adjJet_bound (w : StepBound a d D) (v : ∀ x ∈ wideRange, ‖d x‖ ≤ D)
    (hn : 1 ≤ n) {l : ℕ} (hl : l ≤ 4) {x : ℝ} (hx : x ∈ compactRange) :
    ‖adjJet n l a x‖ ≤ 8*D/n := by
  let r := adjRatio n
  have dp := w.pos
  obtain ⟨h₁,h₂⟩ : 1/2 ≤ r ∧ r ≤ 1 := adjRange hn
  have xp := range_pos hx
  have xu := hx.2
  have rp : 0 ≤ r := by linarith
  have rx : r*x ≤ x := mul_le_of_le_one_left xp.le h₂
  have rxw : r*x ∈ wideRange := ⟨by nlinarith [hx.1],rx.trans xu⟩
  have mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (w.der y).hasDerivWithinAt) v (convex_Icc _ _) (wide hx) rxw
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr rx)] at mv
  have pp : ‖(r:ℂ)^l-1‖ ≤ 4*(1-r) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ rp h₂))]
    have h := one_add_mul_le_pow (by linarith : -2 ≤ r-1) l
    rw [show 1+(r-1)=r by ring] at h
    have h₃ : (l:ℝ) ≤ 4 := by exact_mod_cast hl
    nlinarith
  have nr : 1-r ≤ 1/(n:ℝ) := by
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold r adjRatio
    field_simp
    linarith
  calc
    _ = ‖((r:ℂ)^l-1)*a (r*x)+(a (r*x)-a x)‖ := by
      unfold adjJet r
      congr 1
      ring
    _ ≤ ‖((r:ℂ)^l-1)*a (r*x)‖+‖a (r*x)-a x‖ := norm_add_le _ _
    _ ≤ 4*(1-r)*D+D*(-(r*x-x)) := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul pp (w.bound _ rxw) (norm_nonneg _) (by linarith)) mv
    _ ≤ 8*D*(1-r) := by
      have h : -(r*x-x) ≤ 4*(1-r) := by nlinarith
      linarith [mul_le_mul_of_nonneg_left h dp]
    _ ≤ _ := (mul_le_mul_of_nonneg_left nr (by positivity : 0 ≤ 8*D)).trans_eq (by ring)

lemma StepBound.adjWeight (w : StepBound a d D) (v : StepBound d b D) (n l : ℕ) :
    Weight (adjJet n l a) (adjJet n (l+1) d) :=
  ⟨fun x _ => w.jet_der n l x,fun x _ => (v.jet_der n (l+1) x).continuousAt.continuousWithinAt⟩

lemma onOuter.adjVanish (z : onOuter a) (hn : 1 ≤ n) (l : ℕ) :
    Vanish (adjJet n l a) := by
  obtain ⟨r,u⟩ := adjRange hn
  constructor
  · rw [adjJet,z _ (Or.inl (by linarith)),z _ (Or.inl le_rfl),mul_zero,sub_zero]
  · rw [adjJet,z _ (Or.inr (by linarith)),z _ (Or.inr (by norm_num)),mul_zero,sub_zero]

theorem Smooth4.adjacent (w : Smooth4 a D) (hn : 1 ≤ n) :
    Nonempty (Smooth3 (adjDiff n a) (8*D/n)) := by
  have h : adjDiff n a = adjJet n 1 a := by funext x; simp [adjDiff,dilate,adjJet]
  rw [h]
  refine ⟨⟨adjJet n 2 w.d,adjJet n 3 w.b,adjJet n 4 w.c,
    w.d₀.adjWeight w.d₁ n 1,w.d₁.adjWeight w.d₂ n 2,w.d₂.adjWeight w.d₃ n 3,
    w.support.adjVanish hn 1,(w.support.derivative w.d₀).adjVanish hn 2,?_⟩⟩
  intro x hx
  exact ⟨adjJet_bound w.d₀ w.d₁.bound hn (by decide) hx,
    adjJet_bound w.d₁ w.d₂.bound hn (by decide) hx,
    adjJet_bound w.d₂ w.d₃.bound hn (by decide) hx,
    adjJet_bound w.d₃ w.last hn (by decide) hx⟩

lemma StepBound.weight (w : StepBound a d D) (v : StepBound d b D) : Weight a d :=
  ⟨fun x _ => w.der x,fun x _ => (v.der x).continuousAt.continuousWithinAt⟩

lemma onOuter.vanish (z : onOuter a) : Vanish a :=
  ⟨z _ (Or.inl le_rfl),z _ (Or.inr (by norm_num))⟩

def Smooth4.lower (w : Smooth4 a D) : Smooth3 a (8*D) := by
  have h : D ≤ 8*D := by linarith [w.d₀.pos]
  exact ⟨w.d,w.b,w.c,w.d₀.weight w.d₁,w.d₁.weight w.d₂,w.d₂.weight w.d₃,
    w.support.vanish,(w.support.derivative w.d₀).vanish,
    fun x hx => ⟨(w.d₀.bound x (wide hx)).trans h,(w.d₁.bound x (wide hx)).trans h,
      (w.d₂.bound x (wide hx)).trans h,(w.d₃.bound x (wide hx)).trans h⟩⟩

theorem oscillation_of_smooth4 {q k : ℕ} [NeZero q] {c : Cutoff} {f : ArithmeticFunction ℝ}
    (hc : ContDiff ℝ ∞ c.g) (w : Smooth4 (bump c k f) D) (j s : ℤ) (hs : s=1 ∨ s= -1) :
    Oscillation (scaled q c hc k f j) j s q (hScale j) (2^k) (10982400*(8*D)) :=
  oscillation_of_smooth3 hc w.lower (fun _ hn => w.adjacent hn) j s hs

end
end GoldbachReview
