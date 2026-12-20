import PoissonLayers
import Conjectures.EmberEdisonNumberTheory.LixiangVanDerCorput.AnalyticNumberTheory.ExponentialSums.VanDerCorput


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.ExponentialSums
open MeasureTheory


def arg (j : ℤ) (u x : ℝ) := 2*π*((log x/32)*j-u*x)
def argD (j : ℤ) (u x : ℝ) := 2*π*(x⁻¹/32*j-u)
def argDD (j : ℤ) (x : ℝ) := 2*π*((-1/x^2)/32*j)
def tone (j : ℤ) (u x : ℝ) := Complex.exp ((arg j u x : ℂ)*Complex.I)
def compactRange := Set.Icc (1/2:ℝ) 4

lemma range_pos {x : ℝ} (h : x ∈ compactRange) : 0 < x := by linarith [h.1]

lemma arg_deriv (j : ℤ) (u : ℝ) {x : ℝ} (p : 0 < x) :
    HasDerivAt (arg j u) (argD j u x) x := by
  have t := ((((Real.hasDerivAt_log p.ne').div_const 32).mul_const (j:ℝ)).sub
    ((hasDerivAt_id' x).const_mul u)).const_mul (2*π)
  rw [mul_one] at t
  exact t

lemma arg_second (j : ℤ) (u : ℝ) {x : ℝ} (p : 0 < x) :
    HasDerivAt (argD j u) (argDD j x) x := by
  exact (((((hasDerivAt_id' x).inv p.ne').div_const 32).mul_const (j:ℝ)).sub_const u).const_mul (2*π)

lemma tone_deriv (j : ℤ) (u : ℝ) {x : ℝ} (p : 0 < x) :
    HasDerivAt (tone j u) (tone j u x * ((argD j u x:ℂ) * Complex.I)) x :=
  ((arg_deriv j u p).ofReal_comp.mul_const Complex.I).cexp

lemma tone_continuous (j : ℤ) (u : ℝ) :
    ContinuousOn (tone j u) (Set.Ioi 0) :=
  fun _ h => (tone_deriv j u h).continuousAt.continuousWithinAt

lemma tone_unit (j : ℤ) (u x : ℝ) : ‖tone j u x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma hScale_pos (j : ℤ) : 0 < (hScale j:ℝ) := by
  exact_mod_cast (Nat.one_le_pow (hLevel j) 2 (by decide))

lemma curvature {j : ℤ} (h : j ≠ 0) {x : ℝ} (hx : x ∈ compactRange) :
    (hScale j:ℝ)/1024 ≤ |argDD j x| := by
  have xp := range_pos hx
  have hi : hScale j ≤ j.natAbs := by
    have t := (hScale_range j).1
    omega
  have v : (hScale j:ℝ) ≤ |(j:ℝ)| := by
    have ht : (hScale j:ℝ) ≤ j.natAbs := by exact_mod_cast hi
    simpa using ht
  have y : x^2 ≤ 16 := by nlinarith [hx.2]
  have a : (hScale j:ℝ)*x^2 ≤ |(j:ℝ)| * 16 :=
    mul_le_mul v y (sq_nonneg _) (abs_nonneg _)
  rw [argDD,abs_mul,abs_mul _ (j:ℝ),abs_div,abs_div,abs_neg,abs_one,abs_of_pos (by positivity :
      (0:ℝ) < 2*π), abs_of_pos (by norm_num : (0:ℝ)<32),abs_of_pos (by positivity : 0<x^2)]
  field_simp
  nlinarith [pi_gt_three,abs_nonneg (j:ℝ)]

/-- Uniformly in the linear frequency, including the stationary point.
    At height zero use the length of the support. -/
theorem tone_prefix (j : ℤ) (u : ℝ) {b : ℝ} (hb : b ∈ compactRange) :
    ‖∫ x in (1/2:ℝ)..b, tone j u x‖ ≤ 256 / √(hScale j:ℝ) := by
  by_cases h : j = 0
  · subst j
    have b1 := hb.1
    have t := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/2:ℝ)) (b:=b)
      (f := tone 0 u) (C:=1) (fun x _ => (tone_unit 0 u x).le)
    have e : hScale 0 = 1 := by decide
    rw [e,Nat.cast_one,sqrt_one]
    rw [abs_of_nonneg (by linarith : 0 ≤ b-1/2)] at t
    linarith [hb.2]
  have sub : Set.Icc (1/2:ℝ) b ⊆ compactRange := Set.Icc_subset_Icc_right hb.2
  have c : ContinuousOn (argDD j) (Set.Icc (1/2:ℝ) b) := by
    unfold argDD
    apply continuousOn_const.mul
    apply ContinuousOn.mul _ continuousOn_const
    apply ContinuousOn.div_const
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (range_pos (sub hx)).ne')
  have hp := hScale_pos j
  have t := vanDerCorput_integral_second_deriv hb.1
    (show 0 < (hScale j:ℝ)/1024 by positivity)
    (fun _ hx => arg_deriv j u (range_pos (sub hx)))
    (fun _ hx => arg_second j u (range_pos (sub hx))) c (fun _ hx => curvature h (sub hx))
  rw [sqrt_div hp.le,show √(1024:ℝ) = 32 by rw [show (1024:ℝ)=32^2 by norm_num, sqrt_sq (by norm_num)]] at t
  exact t.trans_eq (by ring)

def oscIntegral (a : ℝ → ℂ) (j : ℤ) (u : ℝ) :=
  ∫ x in (1/2:ℝ)..4, a x * tone j u x

/-- An unweighted derivative test extended to complex amplitudes. -/
theorem weighted_tone {a d : ℝ → ℂ} {B : ℝ} (bp : 0 ≤ B)
    (der : ∀ x ∈ compactRange, HasDerivAt a (d x) x)
    (cont : ContinuousOn d compactRange)
    (top : ‖a 4‖ ≤ B) (db : ∀ x ∈ compactRange, ‖d x‖ ≤ B)
    (j : ℤ) (u : ℝ) :
    ‖oscIntegral a j u‖ ≤ 1280*B/√(hScale j:ℝ) := by
  let V (y : ℝ) := ∫ x in (1/2:ℝ)..y, tone j u x
  have eq : Set.uIcc (1/2:ℝ) 4 = compactRange := Set.uIcc_of_le (by norm_num)
  have h := tone_continuous j u
  have localC := h.mono (show compactRange ⊆ Set.Ioi 0 from fun _ hx => range_pos hx)
  have dv : ∀ y ∈ compactRange, HasDerivAt V (tone j u y) y := by
    intro y hy
    exact intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hy.1 (localC.mono (Set.Icc_subset_Icc_right hy.2)))
      (h.stronglyMeasurableAtFilter isOpen_Ioi y (range_pos hy))
      (tone_deriv j u (range_pos hy)).continuousAt
  have ib := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1/2:ℝ)) (b:=4)
    (u:=a) (u':=d) (v:=V) (v':=tone j u)
    (by rwa [eq]) (by rwa [eq]) (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) cont)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) localC)
  have va : V (1/2) = 0 := by simp [V]
  rw [va,mul_zero,sub_zero] at ib
  have main : ‖a 4 * V 4‖ ≤ B*(256/√(hScale j:ℝ)) := by
    rw [norm_mul]
    exact mul_le_mul top (tone_prefix j u (show (4:ℝ) ∈ compactRange by
      constructor <;> norm_num)) (norm_nonneg _) bp
  have rem := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/2:ℝ)) (b:=4)
    (f := fun x => d x * V x) (C:=B*(256/√(hScale j:ℝ))) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 4)] at hx
      have hx' : x ∈ compactRange := ⟨hx.1.le,hx.2⟩
      rw [norm_mul]
      exact mul_le_mul (db x hx') (tone_prefix j u hx') (norm_nonneg _) bp)
  rw [oscIntegral,ib]
  refine (norm_sub_le ..).trans ((add_le_add main rem).trans ?_)
  have p : 0 < √(hScale j:ℝ) := sqrt_pos.mpr (hScale_pos j)
  rw [abs_of_pos (by norm_num : (0:ℝ)<4-1/2)]
  field_simp
  linarith

end
end GoldbachReview
