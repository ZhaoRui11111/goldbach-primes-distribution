import MainArcOutcome

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}


open scoped ComplexConjugate

lemma mainArcMinor_max (hq : 0 < q) (hX : 0 < X) (T t : ℝ) (a N : ℕ) :
    ‖mainArcMinor X T t q a N‖ ≤
      X^2/q * ∑ j ∈ range q, ‖mainArcMinorCoeff X T t q j N‖ := by
  rw [mainArcMinor_fourier hq hX,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hX,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ (fun j _ => ?_)) (by positivity)
  rw [norm_mul,norm_e,one_mul]

/-- Complex Bessel estimate on the actual minor set, before any enlargement of q. -/
theorem mainArcMinor_bessel (X T t : ℝ) (q j : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, ‖mainArcMinorCoeff X T t q j n‖^2) ≤
      ∫ x in Set.Ioc (0:ℝ) 1 ∩ minorSet X T q,
        primeSquare X x * primeSquare X (x+j/(q:ℝ)+t) := by
  let U := fun x : ℝ => primeWave X x * primeWave X (x+j/(q:ℝ)+t)
  let F := fun x : ℝ => primeSquare X x * primeSquare X (x+j/(q:ℝ)+t)
  let c := mainArcMinorCoeff X T t q j
  let D := Set.Ioc (0:ℝ) 1 ∩ minorSet X T q
  let f := harmonicSum S (fun n : ℕ => (n:ℤ)) c
  have hd : MeasurableSet D := measurableSet_Ioc.inter (minor_measurable q T (T/X))
  have ds : D ⊆ Set.Ioc 0 1 := Set.inter_subset_left
  have hu : Continuous U := by unfold U; simp_rw [primeWave_eq]; unfold e; fun_prop
  have hf : Continuous f := by unfold f harmonicSum e; fun_prop
  have h : IntegrableOn (fun x => ‖f x‖^2) (Set.Ioc 0 1) :=
    (hf.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh : IntegrableOn (fun x => ‖f x‖^2) D := h.mono_set ds
  have e₁ : (∫ x in D, ‖f x‖^2) ≤ ∑ n ∈ S, ‖c n‖^2 := by
    refine (setIntegral_mono_set h (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ ds)).trans_eq ?_
    simpa only [zero_add,intervalIntegral.integral_of_le zero_le_one]
      using harmonic_parseval S (freq:=fun n : ℕ => (n:ℤ)) Int.ofNat_injective c 0
  have hj (n : ℕ) : IntegrableOn
      (fun x => U x * e (-(n:ℝ)*x) * conj (c n)) D := by
    have cont : Continuous (fun x => U x * e (-(n:ℝ)*x) * conj (c n)) := by unfold e; fun_prop
    exact cont.integrableOn_Icc.mono_set (ds.trans Set.Ioc_subset_Icc_self)
  have e₂ : (∫ x in D, U x * conj (f x)) = ((∑ n ∈ S, ‖c n‖^2 : ℝ):ℂ) := by
    calc
      _ = ∑ n ∈ S, ∫ x in D, U x * e (-(n:ℝ)*x) * conj (c n) := by
        rw [← integral_finsetSum _ (fun n _ => hj n)]
        refine setIntegral_congr_fun hd fun x _ => ?_
        unfold f
        rw [harmonicSum,map_sum,mul_sum]
        exact sum_congr rfl fun n _ => by
          rw [map_mul,← Complex.star_def,← e_neg,Int.cast_natCast,neg_mul]
          ring
      _ = _ := by
        rw [Complex.ofReal_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [integral_mul_const,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
        rfl
  have sq : IntegrableOn F D := minor_integrable X T t q j
  have z : ‖∫ x in D, U x * conj (f x)‖ ≤
      ∫ x in D, (F x + ‖f x‖^2)/2 := by
    refine norm_integral_le_of_norm_le ((sq.add hh).div_const 2) (Eventually.of_forall fun x => ?_)
    have he : F x = ‖U x‖^2 := by unfold F U primeSquare; rw [norm_mul,mul_pow]
    rw [he,norm_mul,Complex.norm_conj]
    nlinarith [sq_nonneg (‖U x‖ - ‖f x‖)]
  rw [e₂,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),integral_div,
    integral_add sq hh] at z
  change (∑ n ∈ S, ‖c n‖^2) ≤ ∫ x in D, F x
  linarith

end GoldbachReview
end
