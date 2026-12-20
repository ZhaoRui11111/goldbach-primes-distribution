import ArcFourthWeights

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open LixiangAnalyticNumberTheory.DirichletLFunctions
variable {f q : ℕ} {W : Finset (Sample f)} {K : ℤ → ℝ → ℂ}
  {c : Sample f → ℂ} {μ : Measure ℝ} {D H : ℝ}


def arcLift (d : f ∣ q) (z : Sample f) := DirichletCharacter.changeLevel d (ch z)

lemma arcLift_add (d : f ∣ q) (x : ArcPairIndex f) :
    arcLift d (arcPair x) = arcLift d x.1 * arcLift d x.2 := by
  unfold arcLift
  rw [← map_mul]
  rfl

variable [NeZero q]

lemma arcLift_orthogonal (d : f ∣ q) (x y : ArcPairIndex f) :
    (∑ a : ZMod q, arcLift d (arcPair x) a * conj (arcLift d (arcPair y) a)) =
      if (arcPair x).1 = (arcPair y).1 then (q.totient:ℂ) else 0 := by
  have h : arcLift d (arcPair x) = arcLift d (arcPair y) ↔ (arcPair x).1 = (arcPair y).1 := by
    unfold arcLift
    rw [(DirichletCharacter.changeLevel_injective d).eq_iff]
    exact Additive.toMul.injective.eq_iff
  simpa only [h,Complex.star_def] using
    sum_zmod_mul_conj_eq (arcLift d (arcPair x)) (arcLift d (arcPair y))

def arcWave (d : f ∣ q) (W : Finset (Sample f)) (c : Sample f → ℂ) (K : ℤ → ℝ → ℂ)
    (a : ZMod q) (t : ℝ) :=
  ∑ z ∈ W, c z * K z.2 t * arcLift d z a

def arcDuo (c : Sample f → ℂ) (x : ArcPairIndex f) := c x.1 * c x.2

def arcKPair (K : ℤ → ℝ → ℂ) (x : ArcPairIndex f) (t : ℝ) := K x.1.2 t * K x.2.2 t

def arcCross (K : ℤ → ℝ → ℂ) (x y : ArcPairIndex f) (t : ℝ) :=
  arcKPair K x t * conj (arcKPair K y t)

def arcGram (q : ℕ) (c : Sample f → ℂ) (x y : ArcPairIndex f) :=
  arcDuo c x * conj (arcDuo c y) * (if (arcPair x).1 = (arcPair y).1 then (q.totient:ℂ) else 0)

omit [NeZero q] in
lemma arcWave_sq (d : f ∣ q) (a : ZMod q) (t : ℝ) :
    arcWave d W c K a t ^ 2 =
    ∑ x ∈ W ×ˢ W, arcDuo c x * arcKPair K x t * arcLift d (arcPair x) a := by
  rw [sq,arcWave,sum_mul_sum,sum_product]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rw [arcLift_add,MulChar.mul_apply]
  unfold arcDuo arcKPair
  ring

theorem arcWave_fourth (d : f ∣ q) (t : ℝ) :
    ((∑ a : ZMod q, ‖arcWave d W c K a t‖^4 : ℝ):ℂ) =
    ∑ x ∈ W ×ˢ W, ∑ y ∈ W ×ˢ W, arcGram q c x y * arcCross K x y t := by
  have e (a : ZMod q) :
      ((‖arcWave d W c K a t‖^4:ℝ):ℂ) = arcWave d W c K a t ^ 2 * conj (arcWave d W c K a t ^ 2) := by
    rw [Complex.mul_conj',norm_pow,Complex.ofReal_pow,Complex.ofReal_pow,← pow_mul]
  rw [Complex.ofReal_sum]
  simp only [e,arcWave_sq,map_sum,sum_mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun y _ => ?_
  rw [arcGram,← arcLift_orthogonal d,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [map_mul,arcCross]
  ring

end
end GoldbachReview
