import BoxSeries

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

open Filter
open scoped ArithmeticFunction.zeta

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B A h δ : ℝ} {n L U r : ℕ}

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {v : ℕ → ℝ}


def windowHeight (X F B : ℝ) := ⌈F * (log X)^B⌉₊

structure HeightWindow (q J : ℕ) (X A h : ℝ) : Prop where
  j1 : 1 ≤ J
  height : (q:ℝ)*J ≤ X^(1/2:ℝ)*A
  pos : 0 < h
  lo : h ≤ (q:ℝ)*J
  hi : (q:ℝ)*J ≤ h*A

theorem window_eventually (bp : 0 ≤ B) (dp : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (F : ℝ), 1 ≤ F →
      (q:ℝ)*F ≤ X^(1/2:ℝ) →
      HeightWindow q (windowHeight X F B) X (X^δ) (q*F) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (isLittleO_log_rpow_rpow_atTop B dp).bound (show (0:ℝ)<1/2 by norm_num)]
    with X xp lp cost
  intro q inst F fp big
  have p : 0 < X := by linarith
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have l : 1 ≤ (log X)^B := one_le_rpow lp bp
  simp only [Real.norm_eq_abs,abs_of_pos (by linarith : 0 < log X ^ B),
    abs_of_pos (rpow_pos_of_pos p _)] at cost
  have f : 0 < F := by linarith
  have fj : F ≤ (windowHeight X F B:ℝ) :=
    (le_mul_of_one_le_right f.le l).trans (Nat.le_ceil _)
  have uj : (windowHeight X F B:ℝ) ≤ F*X^δ := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ F*log X^B)).le.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left cost f.le]
  have hj := (mul_le_mul_of_nonneg_left uj qp.le).trans_eq (mul_assoc _ _ _).symm
  exact ⟨by exact_mod_cast fp.trans fj, hj.trans (mul_le_mul_of_nonneg_right big (by positivity)),
    by positivity, mul_le_mul_of_nonneg_left fj qp.le,hj⟩

def primitiveWindow (q J : ℕ) [NeZero q] : Finset (Sample q) :=
  (univ ×ˢ Icc (-(J:ℤ)) (J:ℤ)).filter fun z => (ch z).IsPrimitive

def significant (q J : ℕ) [NeZero q] (s : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) (X : ℝ) :=
  (primitiveWindow q J).filter fun z => 1/X^2 ≤ ‖boxCoeff s k f c X z‖

lemma significant_iff {z : Sample q} :
    z ∈ significant q J s k f c X ↔
      (-(J:ℤ) ≤ z.2 ∧ z.2 ≤ J) ∧ (ch z).IsPrimitive ∧ 1/X^2 ≤ ‖boxCoeff s k f c X z‖ := by
  simp only [significant,primitiveWindow,mem_filter,mem_product,mem_univ,true_and,
    mem_Icc,and_assoc]

omit [NeZero q] in
lemma coeff_norm (xp : 0 < X) (z : Sample q) (s : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) :
    ‖boxCoeff s k f c X z‖ = (∏ i ∈ s, ‖(packets c f k i).eval z‖)/X := by
  rw [boxCoeff,norm_div,norm_mul,norm_e,one_mul,Complex.norm_real,
    Real.norm_of_nonneg xp.le,norm_prod]

lemma significant_product (xp : 0 < X) {z : Sample q} (hz : z ∈ significant q J s k f c X) :
    1 ≤ (∏ i ∈ s, ‖(packets c f k i).eval z‖)*X := by
  have b := (significant_iff.mp hz).2.2
  rw [coeff_norm xp,div_le_div_iff₀ (by positivity) xp] at b
  exact le_of_mul_le_mul_right (by convert b using 1; ring) xp

lemma significant_pos (xp : 0 < X) {z : Sample q} (hz : z ∈ significant q J s k f c X)
    {i : ℕ} (hi : i ∈ s) : 0 < ‖(packets c f k i).eval z‖ := by
  have p := significant_product xp hz
  have z₁ := left_ne_zero_of_mul (zero_lt_one.trans_le p).ne'
  exact lt_of_le_of_ne (norm_nonneg _) ((prod_ne_zero_iff.mp z₁) i hi).symm

/-- Nonemptiness and the coefficient cutoff supply positive lower bounds;
    no layer, factor moments, or auxiliary thresholds are inputs. -/
theorem initialLayer (a : Allowance X A) (hw : HeightWindow q J X A h)
    (act : Active s k X η) (hs : s.card ≤ 10) (kind : ∀ i ∈ s, InputKind (muCut X) (f i))
    (c : Cutoff) (ne : (significant q J s k f c X).Nonempty) :
    ∃ v : ℕ → ℝ, PrimeLayer s v k f c (significant q J s k f c X) J X A h := by
  have xp : 0 < X := by linarith [a.scale]
  let W := significant q J s k f c X
  choose y mem low using (fun i => W.exists_min_image
    (fun z => ‖(packets c f k i).eval z‖) ne)
  refine ⟨fun i => ‖(packets c f k i).eval (y i)‖,hs,kind,ne,hw.j1,
    fun _ hz => (significant_iff.mp hz).1,
    fun i hi => significant_pos xp (mem i) hi,fun i _ z hz => low i z hz,?_,
    hw.height,hw.pos,hw.lo,hw.hi⟩
  exact act.2.trans (mul_le_mul_of_nonneg_right (by linarith [a.big]) xp.le)

omit [NeZero q] in
theorem active_scales (a : Allowance X A) (hw : HeightWindow q J X A h)
    (act : Active s k X η) : (q:ℝ)*J ≤ X^2 ∧ ∀ i ∈ s, lengths k i ≤ X^2 := by
  have p := a.scale
  have ax : A ≤ X := by linarith [a.big,a.budget]
  have half : X^(1/2:ℝ) ≤ X := by
    simpa using rpow_le_rpow_of_exponent_le p.le (show (1/2:ℝ) ≤ 1 by norm_num)
  have prod := act.2.trans (mul_le_mul_of_nonneg_right
    (by linarith [a.big] : (3072:ℝ) ≤ A) (by linarith))
  exact ⟨hw.height.trans ((mul_le_mul half ax (by linarith [a.big]) (by linarith)).trans_eq
    (sq X).symm),fun _ hi => box_lengths a.logsOnly ax prod hi⟩

end
end GoldbachReview
