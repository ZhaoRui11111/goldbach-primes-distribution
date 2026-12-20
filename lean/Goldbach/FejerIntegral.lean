import FejerDiscrete

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

lemma fejer_near_integral {H : ℝ} (hp : 0 ≤ H) (a : ℝ) (N : ℕ) :
    Integrable (fejerNear H a) ∧
    (∫ x in Set.Ioc (0:ℝ) N, fejerNear H a x) ≤ 2*H := by
  have i : Integrable (fejerNear H a) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  refine ⟨i, (setIntegral_le_integral i (Eventually.of_forall (fejerNear_nonneg H a))).trans_eq ?_⟩
  rw [fejerNear,integral_indicator measurableSet_Icc,setIntegral_const,volume_real_Icc,smul_eq_mul,
    max_eq_left (by linarith),mul_one]
  ring

lemma fejer_volume (ord : I.OrdConnected) (sub : I ⊆ Set.Ioo 0 (N:ℝ)) :
    IntegrableOn (I.indicator (fun _ => (1:ℂ))) (Set.Ioc (0:ℝ) N) ∧
    (∫ y in Set.Ioc (0:ℝ) N, I.indicator (fun _ => (1:ℂ)) y) = (volume.real I:ℂ) := by
  have i : IntegrableOn (fun _ => (1:ℂ)) (Set.Ioc (0:ℝ) N) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ⟨i.indicator ord.measurableSet,?_⟩
  rw [setIntegral_indicator ord.measurableSet,Set.inter_eq_self_of_subset_right
    (sub.trans Set.Ioo_subset_Ioc_self),setIntegral_const,Complex.real_smul,mul_one]

theorem fejer_integral (xp : 0 < X) (rp : 1 ≤ R) (nx : (N:ℝ) ≤ 2*X)
    (ord : I.OrdConnected) (sub : I ⊆ Set.Ioo 0 (N:ℝ))
    (ap : 0 ≤ a) (bu : b ≤ 2*X) (l : Set.Ioo a b ⊆ I) (u : I ⊆ Set.Icc a b) :
    ‖(∫ y in (0:ℝ)..N, FejerPoly X R (fejerCoeff X R a b) y) - (volume.real I:ℂ)‖ ≤
    100*X/√(R:ℝ) := by
  let H := 4*X/√(R:ℝ)
  have hp : 0 ≤ H := by unfold H; positivity
  obtain ⟨i,m⟩ := fejer_near_integral hp a N
  obtain ⟨k,n⟩ := fejer_near_integral hp b N
  have g : IntegrableOn (fun _ => 2/√(R:ℝ)) (Set.Ioc (0:ℝ) N) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have d : IntegrableOn (FejerPoly X R (fejerCoeff X R a b)) (Set.Ioc (0:ℝ) N) :=
    (fejer_poly_cont ..).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  obtain ⟨iv,v⟩ := fejer_volume ord sub
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _),← v,← integral_sub d iv]
  refine (norm_integral_le_of_norm_le ((i.integrableOn.add k.integrableOn).add g) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact fejer_point xp rp ap bu l u ⟨hx.1.le,hx.2.trans nx⟩
  · rw [integral_add' (i.integrableOn.add k.integrableOn) g,
      integral_add' i.integrableOn k.integrableOn,setIntegral_const,volume_real_Ioc,sub_zero,
      max_eq_left (Nat.cast_nonneg _),smul_eq_mul]
    refine (add_le_add (add_le_add m n)
      (mul_le_mul_of_nonneg_right nx (by positivity))).trans ?_
    unfold H
    rw [show 2*(4*X/√(R:ℝ))+2*(4*X/√(R:ℝ))+2*X*(2/√(R:ℝ)) = 20*X/√(R:ℝ) by ring]
    gcongr
    norm_num

end
end GoldbachReview
