import BandIntegral

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.ExponentialSums (vanDerCorput_integral_second_deriv)
variable {η X W F α r D B : ℝ} {j : ℤ} {w a d : ℝ → ℂ}

def bandSlide (t : ℝ) := -log t/32
def bandVelocity (t : ℝ) := (-1/32:ℝ)*t⁻¹
def bandSpeed (t : ℝ) := (bandVelocity t:ℂ)

lemma band_slide_small {t : ℝ} (ht : t ∈ compactRange) : |bandSlide t| ≤ 1/2 := by
  have h := log_le_sub_one_of_pos (range_pos ht)
  have g := log_le_sub_one_of_pos (inv_pos.mpr (range_pos ht))
  rw [log_inv] at g
  have v : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ (range_pos ht) (by norm_num)]; linarith [ht.1]
  unfold bandSlide
  exact _root_.abs_le.mpr ⟨by linarith [ht.2],by linarith⟩

lemma band_slide_deriv {t : ℝ} (ht : t ∈ compactRange) :
    HasDerivAt bandSlide (bandVelocity t) t := by
  have h := (Real.hasDerivAt_log (range_pos ht).ne').neg.div_const 32
  unfold bandSlide bandVelocity
  convert h using 1
  ring

lemma band_speed_facts :
    ∃ v₁ v₂ : ℝ → ℂ, Weight bandSpeed v₁ ∧ Weight v₁ v₂ ∧
    ∀ t ∈ compactRange, ‖bandSpeed t‖ ≤ 1 ∧ ‖v₁ t‖ ≤ 1 ∧ ‖v₂ t‖ ≤ 1 := by
  let v₁ := fun t : ℝ => ((1/32*t⁻¹^2:ℝ):ℂ)
  let v₂ := fun t : ℝ => ((-1/16*t⁻¹^3:ℝ):ℂ)
  refine ⟨v₁,v₂,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro t ht
    have h := (hasDerivAt_inv (range_pos ht).ne').const_mul (-1/32)
    unfold bandSpeed bandVelocity v₁
    convert h.ofReal_comp using 1
    push_cast
    ring
  · have hp : ∀ t ∈ compactRange, t ≠ 0 := fun _ ht => (range_pos ht).ne'
    unfold v₁
    fun_prop (disch:=exact hp)
  · intro t ht
    have h := ((hasDerivAt_inv (range_pos ht).ne').pow 2).const_mul (1/32)
    unfold v₁ v₂
    convert h.ofReal_comp using 1
    push_cast
    ring
  · have hp : ∀ t ∈ compactRange, t ≠ 0 := fun _ ht => (range_pos ht).ne'
    unfold v₂
    fun_prop (disch:=exact hp)
  · intro t ht
    have p := inv_pos.mpr (range_pos ht)
    have v : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ (range_pos ht) (by norm_num)]; linarith [ht.1]
    simp only [bandSpeed,bandVelocity,v₁,v₂,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos p,abs_of_pos (by positivity : 0 < t⁻¹^2),abs_of_pos (by positivity : 0 < t⁻¹^3)]
    norm_num
    constructor
    · linarith
    constructor
    · rw [← inv_pow]; linarith [pow_le_pow_left₀ p.le v 2]
    · rw [← inv_pow]; linarith [pow_le_pow_left₀ p.le v 3]

end
end GoldbachReview
