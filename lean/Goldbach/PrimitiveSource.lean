import ConductorSieve
import Conjectures.EmberEdisonNumberTheory.HalfIntegerPerron.AnalyticNumberTheory.DirichletLFunctions.CharacterSums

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


abbrev Source := Σ q : ℕ, DirichletCharacter ℂ q
abbrev SourcePoint := Source × ℤ
def originValue (s : Source) (n : ℕ) := s.2 n
def sourcePhase (n : ℕ) (z : SourcePoint) := originValue z.1 n * e (log n / 32 * z.2)

structure ValidSource (s : Source) (D : ℝ) : Prop where
  positive : 1 ≤ s.1
  bound : (s.1:ℝ) ≤ 2*D
  prim : s.2.IsPrimitive

structure SourceBox (W : Finset SourcePoint) (J : ℕ) (D : ℝ) : Prop where
  d1 : 1 ≤ D
  j1 : 1 ≤ J
  valid : ∀ z ∈ W, ValidSource z.1 D
  height : ∀ z ∈ W, |(z.2:ℝ)| ≤ J

variable {q r m : ℕ} {s t : Source} {D : ℝ}

def raised (s : Source) {m : ℕ} (h : s.1 ∣ m) := DirichletCharacter.changeLevel h s.2

theorem primitive_unique [NeZero m] (p : s.2.IsPrimitive) (u : t.2.IsPrimitive)
    (hs : s.1 ∣ m) (ht : t.1 ∣ m) (e : raised s hs = raised t ht) : s = t := by
  have c := congrArg DirichletCharacter.conductor e
  unfold raised at c
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    show s.2.conductor = s.1 from p,show t.2.conductor = t.1 from u] at c
  rcases s with ⟨q,χ⟩
  rcases t with ⟨r,ψ⟩
  change q = r at c
  subst r
  have h : χ = ψ := DirichletCharacter.changeLevel_injective hs e
  rw [h]

def sourceRatio (s t : Source) : DirichletCharacter ℂ (s.1*t.1) :=
  raised s (Nat.dvd_mul_right _ _) * (raised t (Nat.dvd_mul_left _ _))⁻¹

lemma raised_nat (a : Source) {m n : ℕ} (hm : a.1 ∣ m) (h : n.Coprime m) :
    raised a hm n = originValue a n := by
  have e := DirichletCharacter.changeLevel_eq_cast_of_dvd a.2 hm (ZMod.unitOfCoprime n h)
  rw [ZMod.coe_unitOfCoprime,ZMod.cast_natCast hm] at e
  exact e

lemma sourceRatio_value (s t : Source) (n : ℕ) :
    sourceRatio s t n = originValue s n * conj (originValue t n) := by
  by_cases h : n.Coprime (s.1*t.1)
  · rw [sourceRatio,MulChar.mul_apply,← star_char_apply,Complex.star_def,
      raised_nat _ _ h,raised_nat _ _ h]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  unfold originValue
  rw [Nat.coprime_mul_iff_right,not_and_or] at h
  rcases h with h|h
  · rw [s.2.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp h),zero_mul]
  · rw [t.2.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp h),map_zero,mul_zero]

theorem source_cancellation (a : ValidSource s D) (b : ValidSource t D) (d : 1 ≤ D)
    (ne : s ≠ t) (L N : ℕ) :
    ‖∑ n ∈ Ioc L N, originValue s n * conj (originValue t n)‖ ≤ 16*D*log (2*D) := by
  have pos : 1 ≤ s.1*t.1 := Nat.mul_pos a.positive b.positive
  let : NeZero (s.1*t.1) := ⟨by omega⟩
  have np : sourceRatio s t ≠ 1 := by
    intro e
    exact ne (primitive_unique a.prim b.prim (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
      (mul_inv_eq_one.mp e))
  have two : 2 ≤ s.1*t.1 := by
    by_contra! h
    exact np (DirichletCharacter.level_one' _ (by omega))
  have up : ((s.1*t.1:ℕ):ℝ) ≤ (2*D)^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul a.bound b.bound (by positivity) (by linarith)
  have mp : (1:ℝ) ≤ (s.1*t.1:ℕ) := by exact_mod_cast pos
  have sqb := sqrt_le_sqrt up
  rw [sqrt_sq (by linarith)] at sqb
  have lb := log_le_log (by linarith) up
  rw [log_pow,Nat.cast_ofNat] at lb
  have t₁ := AnalyticNumberTheory.DirichletLFunctions.polya_vinogradov_Ioc two np L N
  simp only [sourceRatio_value] at t₁
  have p := log_nonneg mp
  exact t₁.trans ((mul_le_mul (mul_le_mul_of_nonneg_left sqb (by norm_num : (0:ℝ) ≤ 4))
    lb p (by linarith)).trans_eq (by ring))

end
end GoldbachReview
