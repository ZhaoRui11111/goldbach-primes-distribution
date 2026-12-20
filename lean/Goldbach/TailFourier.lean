import TailJumps

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

namespace GoldbachReview

open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open MeasureTheory



variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}


lemma tail_half_sign (nz : k ≠ 0) :
    e (-(k*(1/(2*(k.natAbs:ℝ))))) = -1 := by
  have eq : e (1/2) = -1 := by
    unfold e
    have u : (2:ℂ)*π*((1/2:ℝ):ℂ)*Complex.I = π*Complex.I := by push_cast; ring
    rw [u,Complex.exp_pi_mul_I]
  have n : (k:ℝ) ≠ 0 := by exact_mod_cast nz
  rw [show (k.natAbs:ℝ) = |(k:ℝ)| by simp]
  rcases lt_or_gt_of_ne n with m|m
  · rw [abs_of_neg m,show -((k:ℝ)*(1/(2* -(k:ℝ)))) = 1/2 by field_simp,eq]
  · rw [abs_of_pos m,show (k:ℝ)*(1/(2*(k:ℝ))) = 1/2 by field_simp,e_neg,eq]
    simp

lemma tail_coeff_shift (per : Function.Periodic U 1) (iu : IntegrableOn U shiftDomain)
    (k : ℤ) (sign : e (-((k:ℝ)*h)) = -1) :
    (∫ x in shiftDomain, ((U x - U (x+h):ℝ):ℂ)*e (-((k:ℝ)*x))) =
      2 * minorCoeff U k := by
  let f := fun x => (U x:ℂ)*e (-((k:ℝ)*x))
  have p : Function.Periodic f 1 := by
    intro x
    simp only [f,per x,show -((k:ℝ)*(x+1)) = -(k*x)+((-k:ℤ):ℝ) by push_cast; ring,e_add_int]
  have a : (∫ x in shiftDomain, f (x+h)) = ∫ x in shiftDomain, f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right,zero_add,add_comm 1 h,
      integral_add_one_eq_of_periodic _ p,intervalIntegral.integral_of_le zero_le_one]
  have b (x : ℝ) : (U (x+h):ℂ) * e (-(k*x)) = - f (x+h) := by
    rw [show f (x+h) = (U (x+h):ℂ)*e (-(k*(x+h))) from rfl,
      show -((k:ℝ)*(x+h)) = -(k*x)+ -(k*h) by ring,e_add,sign]
    ring
  have v : (∫ x in shiftDomain, (U (x+h):ℂ)*e (-(k*x))) = -minorCoeff U k := by
    simp_rw [b]
    rw [integral_neg,a]
    rfl
  simp only [Complex.ofReal_sub,sub_mul]
  rw [integral_sub (minor_coeff_int iu k) (minor_coeff_int (shift_int per iu h) k),v,
    minorCoeff]
  ring

theorem tail_decay (S : Finset ℝ) (lp : 0 ≤ L) (mp : 0 ≤ M)
    (per : Function.Periodic U 1) (mu : Measurable U)
    (bounded : ∀ x, 0 ≤ U x ∧ U x ≤ M)
    (lip : ∀ x ∈ shiftDomain, ∀ y ∈ shiftDomain, x ≤ y →
      (∀ z ∈ Set.Icc x y, z ∉ S) → |U x - U y| ≤ L*(y-x))
    (price : L + M*((S.card:ℝ)+1) ≤ X^10) : FarDecay X U := by
  intro k large
  have kp : 0 < (k.natAbs:ℝ) := (by positivity : 0 ≤ X^40).trans_lt large
  have kn : k ≠ 0 := by intro e; simp [e] at kp
  let h := 1 / (2*(k.natAbs:ℝ))
  have hp : 0 ≤ h := by unfold h; positivity
  have iu : IntegrableOn U shiftDomain := by
    have m : IntegrableOn (fun _ : ℝ => M) shiftDomain :=
      integrableOn_const measure_Ioc_lt_top.ne
    exact m.mono' mu.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (bounded x).1]; exact (bounded x).2)
  obtain ⟨iv,b⟩ := tail_visits_integral (insert 1 S) hp
  have ic : IntegrableOn (fun _ : ℝ => L*h) shiftDomain :=
    integrableOn_const measure_Ioc_lt_top.ne
  have e : ‖2 * minorCoeff U k‖ ≤
      ∫ x in shiftDomain, L*h + M*tailVisits (insert 1 S) h x := by
    rw [← tail_coeff_shift (h:=h) per iu k (tail_half_sign kn)]
    refine norm_integral_le_of_norm_le (ic.add (iv.const_mul M)) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet shiftDomain from measurableSet_Ioc)]
      with x hx
    rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact tail_jump S lp mp bounded lip hp hx
  rw [norm_mul,Complex.norm_ofNat,integral_add ic (iv.const_mul M),setIntegral_const,integral_const_mul,
    Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,one_smul] at e
  have c : ((insert (1:ℝ) S).card:ℝ) ≤ S.card+1 := by exact_mod_cast card_insert_le 1 S
  have d := b.trans (mul_le_mul_of_nonneg_right c hp)
  have t := (add_le_add le_rfl (mul_le_mul_of_nonneg_left d mp) :
    L*h + _ ≤ _)
  calc
    _ ≤ 2*‖minorCoeff U k‖ := by linarith [norm_nonneg (minorCoeff U k)]
    _ ≤ (L+M*((S.card:ℝ)+1))*h := (e.trans t).trans_eq (by ring)
    _ ≤ X^10*h := mul_le_mul_of_nonneg_right price hp
    _ ≤ _ := by
      rw [show X^10*h = X^10/(2*k.natAbs) by unfold h; ring]
      exact div_le_div_of_nonneg_left (by positivity) kp (by linarith)

end
end GoldbachReview
