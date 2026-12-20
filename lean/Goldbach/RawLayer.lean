import Allowance


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

variable {ι : Type*} {q J : ℕ} {s : Finset ι} {p : ι → Poly} {m v : ι → ℝ}
  {C X A h : ℝ} {W : Finset (Sample q)}

/-- Inputs before expansion, with no subproduct or moment estimates. -/
structure LayerInput (s : Finset ι) (v m : ι → ℝ) (p : ι → Poly) (W : Finset (Sample q))
    (J : ℕ) (C X A h : ℝ) : Prop where
  factors : Factors q s p m C
  coeff : C ≤ A
  ne : W.Nonempty
  j1 : 1 ≤ J
  heights : Heights W J
  vpos : ∀ i ∈ s, 0 < v i
  large : ∀ i ∈ s, ∀ z ∈ W, v i ≤ ‖(p i).eval z‖
  prod : (∏ i ∈ s, m i) ≤ A*X
  height : (q:ℝ)*J ≤ X^(1/2:ℝ)*A
  pos : 0 < h
  bandLo : h ≤ (q:ℝ)*J
  bandHi : (q:ℝ)*J ≤ h*A

structure Raw (s : Finset ι) (v m : ι → ℝ) (p : ι → Poly) (W : Finset (Sample q))
    (J : ℕ) (C X A h : ℝ) : Prop extends LayerInput s v m p W J C X A h where
  budget : Allowance X A

/-- Only factors beyond the range of the elementary fourth moment need
    further analysis. The hypothesis is vacuous when all factors are short. -/
def LongBound (s : Finset ι) (m : ι → ℝ) (p : ι → Poly) (W : Finset (Sample q))
    (J : ℕ) (X A : ℝ) : Prop :=
  ∀ i ∈ s, A*((q:ℝ)*J+X^(2/5:ℝ)) < m i^2 →
    (∑ z ∈ W, ‖(p i).eval z‖^4) ≤ A^10 * m i^2 * ((q:ℝ)*J+X^(2/5:ℝ))

theorem allShort (sh : ∀ i ∈ s, m i^2 ≤ A*((q:ℝ)*J+X^(2/5:ℝ))) :
    LongBound s m p W J X A :=
  fun i hi gt => False.elim (not_lt_of_ge (sh i hi) gt)

lemma Allowance.toK (b : Allowance X A) : A ≤ A^100 := by
  simpa using (pow_le_pow_right₀ b.one (show 1 ≤ 100 by decide))

theorem Raw.family (b : Raw s v m p W J C X A h) :
    Nonempty (Family s v m W J (A^100)) := by
  obtain ⟨n1, nu,_⟩ := b.factors.size b.budget b.prod
  exact b.factors.build b.ne b.j1 b.heights b.vpos b.large b.budget.one
    (fun n hn hu => b.budget.divisors n hn (hu.trans nu))
    (by linarith [b.budget.big,b.budget.toK])
    (b.budget.price_le n1 nu (by linarith [b.factors.c1]) b.coeff)

variable [NeZero q]

/-- A short factor needs neither Poisson summation nor any smoothness. -/
theorem Factors.short (f : Factors q s p m C) (a : LogBudget X A) (c : C ≤ A)
    (hj : 1 ≤ J) (hw : Heights W J) {i : ι} (hi : i ∈ s) (u : m i ≤ X^2)
    (small : m i^2 ≤ A*((q:ℝ)*J+X^(2/5:ℝ))) :
    (∑ z ∈ W, ‖(p i).eval z‖^4) ≤ A^10 * m i^2 * ((q:ℝ)*J+X^(2/5:ℝ)) := by
  let G := (q:ℝ)*J+X^(2/5:ℝ)
  have m1 := f.m1 i hi
  have mp : 0 < m i := by linarith
  have cp : 0 ≤ C := by linarith [f.c1]
  have ap : 0 < A := by linarith [a.big]
  have xp : 0 < X := by linarith [a.scale]
  have gp : 0 < G := by unfold G; positivity
  have one := a.one
  have lg := a.logSquare m1 u
  have z0 : 0 ≤ 1+log (4*m i^2) := by
    have := log_nonneg (show 1 ≤ 4*m i^2 by nlinarith)
    linarith
  have le : (q:ℝ)*J+4*m i^2 ≤ 5*A*G := by
    have low : (q:ℝ)*J ≤ G := le_add_of_nonneg_right (by positivity)
    have t : G ≤ A*G := le_mul_of_one_le_left gp.le one
    change m i^2 ≤ A*G at small
    linarith
  have r := shortFourth (f.shape hi) m1 cp (fun n hn => f.coeff i hi n (mem_filter.mp hn).1)
    hj hw
  simp only [Poly.eval_unitsOnly] at r
  refine r.trans ?_
  calc
    _ ≤ 128*A^4*A^3*m i^2*(5*A*G) := by gcongr
    _ = 640*A^8*m i^2*G := by ring
    _ ≤ A^2*A^8*m i^2*G := by
      have : 640 ≤ A^2 := by nlinarith [a.big]
      gcongr
    _ = A^10*m i^2*G := by ring

theorem Raw.short (b : Raw s v m p W J C X A h) {i : ι} (hi : i ∈ s)
    (small : m i^2 ≤ A*((q:ℝ)*J+X^(2/5:ℝ))) :
    (∑ z ∈ W, ‖(p i).eval z‖^4) ≤ A^10 * m i^2 * ((q:ℝ)*J+X^(2/5:ℝ)) := by
  exact b.factors.short b.budget.logsOnly b.coeff b.j1 b.heights hi
    ((b.factors.size b.budget b.prod).2.2 i hi) small

theorem Raw.fourth (b : Raw s v m p W J C X A h) (long : LongBound s m p W J X A)
    {G : ℝ} (gp : 0 < G) (upper : (q:ℝ)*J ≤ A*G) (extra : X^(2/5:ℝ) ≤ G) :
    Fourth W s m (fun i z => (p i).eval z) (A^100) G := by
  have a := b.budget
  have ap : 0 < A := by linarith [a.big]
  have le : (q:ℝ)*J+X^(2/5:ℝ) ≤ 2*A*G := by
    linarith [le_mul_of_one_le_left gp.le a.one]
  intro i hi
  have h : (∑ z ∈ W, ‖(p i).eval z‖^4) ≤ A^10*m i^2*((q:ℝ)*J+X^(2/5:ℝ)) := by
    rcases le_or_gt (m i^2) (A*((q:ℝ)*J+X^(2/5:ℝ))) with t|t
    · exact b.short hi t
    · exact long i hi t
  refine h.trans ?_
  calc
    _ ≤ A^10*m i^2*(2*A*G) := mul_le_mul_of_nonneg_left le (by positivity)
    _ = 2*A^11*m i^2*G := by ring
    _ ≤ A*A^11*m i^2*G := by
      have : 2 ≤ A := by linarith [a.big]
      gcongr
    _ = A^12*m i^2*G := by ring
    _ ≤ A^200*m i^2*G := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ a.one (show 12 ≤ 200 by decide)) (sq_nonneg _)) gp.le
    _ = (A^100)^2*m i^2*G := by rw [← pow_mul]

theorem Raw.fourthAt (b : Raw s v m p W J C X A h) (long : LongBound s m p W J X A)
    {t : ℝ} (ex : 2/5 ≤ t) (high : (q:ℝ)*J ≤ X^t*A) :
    Fourth W s m (fun i z => (p i).eval z) (A^100) (X^t*A^100) := by
  have a := b.budget
  have ap : 0 < A := by linarith [a.big]
  have xp : 0 < X := by linarith [a.scale]
  have hh := rpow_le_rpow_of_exponent_le a.scale.le ex
  have t1 : 1 ≤ A^100 := a.one.trans a.toK
  refine b.fourth long (by positivity) ?_ (hh.trans (le_mul_of_one_le_right (by positivity) t1))
  rw [mul_comm A]
  exact high.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) t1) ap.le)

theorem Raw.box (b : Raw s v m p W J C X A h) (long : LongBound s m p W J X A) :
    Nonempty (Box s v m (fun i z => (p i).eval z) W J (A^100) X h) := by
  have a := b.budget
  have xp : 0 < X := by linarith [a.scale]
  obtain ⟨f⟩ := b.family
  refine ⟨⟨f,b.large,a.scale,b.pos,?_,?_,?_,b.fourthAt long (by norm_num) b.height⟩⟩
  · rw [mul_comm X]
    exact b.prod.trans (mul_le_mul_of_nonneg_right a.toK xp.le)
  · exact b.height.trans (mul_le_mul_of_nonneg_left a.toK (by positivity))
  · exact b.bandHi.trans (mul_le_mul_of_nonneg_left a.toK b.pos.le)

end
end GoldbachReview
