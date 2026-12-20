import G13Replacement
import G15Operators

/-! # 16　全圆分解

合并小系数与高频误差，定义小弧积分和全长行界。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace GoldbachReview

open Finset
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
open MeasureTheory

section
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X η F B W x : ℝ} {i : ℕ} {w : ℝ → ℂ}

/-! ### GaussSmallMap -/

lemma arcWindow_below (q a : ℕ) [NeZero q] (S : Finset SourcePoint)
    (b : SourcePoint → ℂ) (K : ℤ → ℝ → ℂ) (X ξ : ℝ) :
    arcWindow q a S (belowCut X b) K ξ =
    arcWindow q a (S.filter fun z => ‖b z‖ < 1/X^2) b K ξ := by
  simp only [arcWindow,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases t : ‖b z‖ < (X^2)⁻¹ <;> simp [belowCut,t]

def tinyMap (X η B : ℝ) (i : ℕ) (x : ℝ) : BoxFunc :=
  fun r u => arcOperator (primeCutoff_smooth η) X (volumeScale (slots r) (extendIndex u))
    B i (belowCut X (sourceCoeff (slots r) (extendIndex u)
      (ingredients (muCut X) r) standardCutoff X)) x

lemma tinyMap_tile (xp : 1 < X) (η B : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ha : (q,a) ∈ arcList X) (t : x ∈ scaleTile X (q,a) i) :
    arcFold X η (tinyMap X η B i x) =
      arcTiny q a X η (arcOffsetX X (q,a) x) (2^i) B := by
  have big : (q:ℝ)*2^i ≤ X^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    exact tile_size ha t
  apply arcFold_congr
  intro r _ u _
  unfold tinyMap
  rw [on_tile _ xp.le _ _ _ _ hx ha t,branch_eq_window _ _ _ _ _ _
    (one_le_pow₀ (by norm_num)) big,arcWindow_below]
  rfl

def tinyCost (X η B : ℝ) := 12*(1024/η)*exp 16*(1+log X)^2 * (6*log X^B/X^3)

lemma tinyCost_pos (xp : 1 < X) (hp : 0 < η) (B : ℝ) :
    0 ≤ tinyCost X η B := by
  have p : 0 < X := by linarith
  have h := log_pos xp
  unfold tinyCost
  positivity

lemma operator_effective (xp : 1 < X) (hp : 0 < η) (wp : 0 < W)
    (low : η*X ≤ 1024*W) (B : ℝ) :
    operatorCost X W * (6*log X^B/X^3) ≤ tinyCost X η B := by
  have p : 0 < X := by linarith
  have h := log_pos xp
  have b : X/W ≤ 1024/η := (div_le_div_iff₀ wp hp).mpr (by linarith)
  unfold operatorCost tinyCost
  gcongr

theorem tinyMap_integral (xp : 1 < X) (lg : 1 ≤ log X) (hp : 0 < η) (hu : η ≤ 1)
    (bp : 0 ≤ B) (i : ℕ) :
    IntegrableOn (fun x => ‖arcFold X η (tinyMap X η B i x)‖^2) (Set.Ioc 0 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, ‖arcFold X η (tinyMap X η B i x)‖^2) ≤
      foldCost X ^ 2 * tinyCost X η B := by
  apply arcFold_integral xp η (tinyMap X η B i) _ (tinyCost_pos xp hp B)
  · exact fun _ _ _ _ => arcOperator_measurable _ _ _ _ _ _
  intro r _ u m
  have wp : 0 < volumeScale (slots r) (extendIndex u) :=
    zero_lt_one.trans_le (volume_one _ _)
  have low := (mem_filter.mp m).2.1
  refine ⟨operator_integrable _ xp wp _ _ _,?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact (operator_small (primeCutoff_smooth η) (fun t => (primeCutoff_bounds hp hu t).1)
    xp lg wp bp i _).trans (operator_effective xp hp wp low B)

end

section
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {X B G : ℝ}

/-! ### GaussSmallCost -/

lemma foldCost_log : LogBound foldCost := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  exact (LogBound.const (by norm_num : (0:ℝ) ≤ 1024)).mul
    (((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l).pow 10)

def tinyNumerator (X G B : ℝ) :=
  8*(1+log X) * (foldCost X ^ 2 *
    (12*(1024*log X^(2*G+40))*exp 16*(1+log X)^2 * (6*log X^B)))

lemma tinyNumerator_log (gp : 0 ≤ G) (bp : 0 ≤ B) :
    LogBound (fun X => tinyNumerator X G B) := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have a := (LogBound.const (by norm_num : (0:ℝ) ≤ 1024)).mul
    (LogBound.lg.rpow (by positivity : 0 ≤ 2*G+40))
  have b := (((LogBound.const (by norm_num : (0:ℝ) ≤ 12)).mul a).mul
    (LogBound.const (exp_pos 16).le)).mul (l.pow 2)
  have e := (LogBound.const (by norm_num : (0:ℝ) ≤ 6)).mul (LogBound.lg.rpow bp)
  exact ((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l).mul
    ((foldCost_log.pow 2).mul (b.mul e))

lemma tinyCost_eventually (gp : 0 ≤ G) (bp : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop,
      ((range (depth X+1)).card:ℝ) * (foldCost X^2 * tinyCost X (primeWidth X G) B) ≤
        log X ^ (-G-10) := by
  obtain ⟨C,_,h⟩ := tinyNumerator_log gp bp
  filter_upwards [h,eventually_gt_atTop 1,primeWidth_bounds gp,
    (isLittleO_log_rpow_rpow_atTop (C+(G+10)) (by norm_num : (0:ℝ)<3)).bound zero_lt_one]
    with X m xp w b
  have x : 0 < X := by linarith
  have l := log_pos xp
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < log X^(C+(G+10))),one_mul,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < X^(3:ℝ)),
    rpow_add l,show X ^ (3:ℝ) = X^3 by norm_cast] at b
  rw [card_range,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (depth_bound xp)
    (mul_nonneg (sq_nonneg _) (tinyCost_pos xp w.1 B))).trans ?_
  calc
    _ = tinyNumerator X G B / X^3 := by
      rw [tinyNumerator,tinyCost,primeWidth,rpow_neg l.le,div_inv_eq_mul]
      ring
    _ ≤ log X ^ C / X^3 := div_le_div_of_nonneg_right m.2 (by positivity)
    _ ≤ _ := by
      rw [show (-G-10:ℝ) = -(G+10) by ring,rpow_neg l.le,← one_div,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact b

end

section
variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {G B : ℝ}

/-! ### GaussTiny -/

def tinyMajor (X η B x : ℝ) := ∑ i ∈ range (depth X+1), ‖arcFold X η (tinyMap X η B i x)‖^2

theorem gauss_tiny (gp : 0 ≤ G) (bp : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∃ H : ℝ → ℝ, IntegrableOn H (Set.Ioc 0 1) ∧
      (∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ (q a i : ℕ) [NeZero q], (q,a) ∈ arcList X →
        x ∈ scaleTile X (q,a) i →
        ‖arcTiny q a X (primeWidth X G) (arcOffsetX X (q,a) x) (2^i) B‖^2 ≤ H x) ∧
      X*(∫ x in Set.Ioc (0:ℝ) 1, H x) ≤ log X^(-G-10) := by
  filter_upwards [tinyCost_eventually gp bp,eventually_gt_atTop 1,primeWidth_bounds gp,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X d xp w l
  let η := primeWidth X G
  let f := fun (i : ℕ) (x : ℝ) => ‖arcFold X η (tinyMap X η B i x)‖^2
  obtain ⟨ih,hi⟩ := gauss_integral_sum (X:=X) (range (depth X+1)) f
    (foldCost X^2*tinyCost X η B) (fun i _ => tinyMap_integral xp l w.1 w.2.1 bp i)
  refine ⟨tinyMajor X η B,ih,?_,hi.trans d⟩
  intro x hx q a i inst ha t
  rw [← tinyMap_tile xp (primeWidth X G) B ⟨hx.1.le,hx.2⟩ ha t]
  exact single_le_sum (f:=fun j => f j x) (fun _ _ => sq_nonneg _) (tile_index xp.le ha t)

end

section
variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}
variable {i : ℕ} {j : ℤ} {η D x : ℝ}

/-! ### SingleHeight -/

def ray (q a : ℕ) (b : SourcePoint → ℂ) (j : ℤ) :=
  if _ : NeZero q then ∑ s ∈ arcSources q, arcFactor q a s * b (s,j) else 0

lemma ray_eq (a : ℕ) (b : SourcePoint → ℂ) (j : ℤ) :
    ray q a b j = ∑ s ∈ arcSources q, arcFactor q a s * b (s,j) :=
  dite_eq_left (show NeZero q from inferInstance)

theorem ray_total (x1 : 1 < X) (fp : 1 ≤ F) (j : ℤ) (b : SourcePoint → ℂ) :
    (∑ q ∈ Icc 1 (maxSource X F), ∑ a ∈ Icc 0 q, ‖ray q a b j‖^2) ≤
    12*(1+log X)^2 * ∑ s ∈ fixedSources (maxSource X F), ‖b (s,j)‖^2 := by
  let Q := maxSource X F
  have pq : (Q:ℝ) ≤ X :=
    (le_mul_of_one_le_right (Nat.cast_nonneg Q) fp).trans
      ((from_window x1 fp le_rfl).trans (rpow_le_self_of_one_le x1.le (by norm_num)))
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, 2*∑ s ∈ fixedSources Q with s.1 ∣ q,
        (s.1:ℝ)/q.totient * ‖b (s,j)‖^2 := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨l,u⟩ := mem_Icc.mp hq
      let inst : NeZero q := ⟨Nat.ne_of_gt l⟩
      have m : ((fixedSources Q).filter fun s => s.1 ∣ q) = arcSources q := by
        ext s
        rw [mem_filter,fixedSources_mem,arcSources_mem]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1 l,
          (Nat.le_of_dvd l h.1).trans u⟩,h.2⟩,h.1⟩⟩
      simp_rw [ray_eq,m]
      exact numerators_interval q fun s => b (s,j)
    _ ≤ _ := by
      rw [← mul_sum,show (12:ℝ)*(1+log X)^2 = 2*(6*(1+log X)^2) by ring,
        mul_assoc 2]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simp only [sum_filter]
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun s hs => ?_
      have h := totient_multiples x1.le pq (fixedSources_mem.mp hs).1.1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
      rw [sum_filter,sum_mul]
      simp only [ite_mul,zero_mul,le_refl]

def rayPiece (hw : ContDiff ℝ ∞ w) (X W : ℝ) (i : ℕ) (b : SourcePoint → ℂ)
    (j : ℤ) (x : ℝ) :=
  ∑ p ∈ arcList X, (scaleTile X p i).indicator
    (fun y => ray p.1 p.2 b j * arcKernel hw X W j (arcOffsetX X p y)) x

lemma continuous_kernel (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) :
    Continuous (arcKernel hw X W j) := by
  let s : Source := ⟨1,1⟩
  have h := packet_continuous hw X W {j} (fun _ => 1) s
  have a : sourcePacket hw X W {j} (fun _ => 1) s = arcKernel hw X W j := by
    ext t
    simp only [sourcePacket,sum_singleton,one_mul]
  rw [a] at h
  exact h

lemma rayPiece_measurable (hw : ContDiff ℝ ∞ w) (X W : ℝ) (i : ℕ)
    (b : SourcePoint → ℂ) (j : ℤ) : Measurable (rayPiece hw X W i b j) := by
  refine Finset.measurable_fun_sum _ fun p _ => Measurable.indicator ?_ (tile_measurable _ _ _)
  exact measurable_const.mul ((continuous_kernel hw X W j).measurable.comp
    (show Measurable (arcOffsetX X p) by unfold arcOffsetX; fun_prop))

/-! ### HeightMass -/

def arcSlab (X F : ℝ) (q a : ℕ) :=
  Set.Icc ((a:ℝ)/q-2*F/X) ((a:ℝ)/q+2*F/X)

lemma tile_slab (xp : 0 < X) {p : ArcIndex} (h : x ∈ scaleTile X p i) :
    x ∈ arcSlab X (2^i) p.1 p.2 := by
  have u := (tile_bounds h).1
  rw [arcOffsetX,abs_mul,abs_of_pos xp,mul_comm,← lt_div_iff₀ xp] at u
  obtain ⟨a,b⟩ := _root_.abs_lt.mp u
  exact ⟨by linarith,by linarith⟩

def rayCharge (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) (q a : ℕ) :=
  (arcSlab X F q a).indicator fun _ => ‖ray q a b j‖^2

lemma rayCharge_nn (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) (q a : ℕ) (x : ℝ) :
    0 ≤ rayCharge X F b j q a x := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

lemma rayCharge_int (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) (q a : ℕ) :
    Integrable (rayCharge X F b j q a) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)

lemma rayCharge_area (xp : 0 < X) (fp : 1 ≤ F) (b : SourcePoint → ℂ)
    (j : ℤ) (q a : ℕ) :
    X * (∫ x, rayCharge X F b j q a x) = 4*F*‖ray q a b j‖^2 := by
  have p : 0 < F := by linarith
  unfold rayCharge arcSlab
  rw [integral_indicator measurableSet_Icc,setIntegral_const,volume_real_Icc,smul_eq_mul,
    show (a:ℝ)/q+2*F/X-((a:ℝ)/q-2*F/X) = 4*F/X by ring,max_eq_left (by positivity)]
  field_simp

def allCharges (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) (x : ℝ) :=
  ∑ q ∈ Icc 1 (maxSource X F), ∑ a ∈ Icc 0 q, rayCharge X F b j q a x

lemma allCharges_nn (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) (x : ℝ) :
    0 ≤ allCharges X F b j x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => rayCharge_nn _ _ _ _ _ _ _

lemma allCharges_int (X F : ℝ) (b : SourcePoint → ℂ) (j : ℤ) :
    Integrable (allCharges X F b j) :=
  integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => rayCharge_int X F b j q a

lemma allCharges_area (x : 1 < X) (fp : 1 ≤ F) (b : SourcePoint → ℂ) (j : ℤ) :
    X * (∫ y, allCharges X F b j y) ≤ 4*F*(12*(1+log X)^2 *
      ∑ s ∈ fixedSources (maxSource X F), ‖b (s,j)‖^2) := by
  have xp : 0 < X := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ray_total x fp j b) (by linarith : 0 ≤ 4*F))
  unfold allCharges
  rw [integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun a _ =>
    rayCharge_int X F b j q a),mul_sum,mul_sum]
  refine le_of_eq (sum_congr rfl fun q _ => ?_)
  rw [integral_finsetSum _ (fun a _ => rayCharge_int X F b j q a),mul_sum,mul_sum]
  exact sum_congr rfl fun a _ => rayCharge_area xp fp b j q a

lemma ray_value (hw : ContDiff ℝ ∞ w) (xp : 1 < X) (W : ℝ) (b : SourcePoint → ℂ)
    (j : ℤ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    {p : ArcIndex} (hp : p ∈ arcList X) (t : x ∈ scaleTile X p i) :
    rayPiece hw X W i b j x = ray p.1 p.2 b j * arcKernel hw X W j (arcOffsetX X p x) := by
  unfold rayPiece
  rw [sum_eq_single_of_mem _ hp,Set.indicator_of_mem t]
  exact fun z hz ne => Set.indicator_of_notMem
    (fun m => ne (tile_unique xp.le hx hp t hz m).1) _

lemma ray_major (hw : ContDiff ℝ ∞ w) (xp : 1 < X) (b : SourcePoint → ℂ) (j : ℤ)
    (hc : ∀ t, |t| ≤ 2*2^i → ‖arcKernel hw X W j t‖ ≤ D)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖rayPiece hw X W i b j x‖^2 ≤ D^2 * allCharges X (2^i) b j x := by
  rcases em (∃ p ∈ arcList X, x ∈ scaleTile X p i) with ⟨p,hp,t⟩|h
  · rw [ray_value hw xp _ _ _ hx hp t,norm_mul,mul_pow,mul_comm]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc _ (tile_bounds t).1.le) _)
      ?_ (sq_nonneg _) (sq_nonneg _)
    have m := arcList_iff.mp hp
    have u := tile_size hp t
    rw [sqrt_eq_rpow] at u
    have r : p.1 ∈ Icc 1 (maxSource X (2^i)) :=
      mem_Icc.mpr ⟨m.1.1,Nat.le_floor ((le_div_iff₀ (by positivity)).mpr u)⟩
    have e : ‖ray p.1 p.2 b j‖^2 = rayCharge X (2^i) b j p.1 p.2 x :=
      (Set.indicator_of_mem (tile_slab (by linarith : 0 < X) t) (fun _ => ‖ray p.1 p.2 b j‖^2)).symm
    refine e.le.trans ?_
    unfold allCharges
    refine le_trans ?_ (single_le_sum (f:=fun q => ∑ a ∈ Icc 0 q, rayCharge X (2^i) b j q a x)
      (fun _ _ => sum_nonneg fun _ _ => rayCharge_nn _ _ _ _ _ _ _) r)
    exact single_le_sum (f:=fun a => rayCharge X (2^i) b j p.1 a x)
      (fun _ _ => rayCharge_nn _ _ _ _ _ _ _) (mem_Icc.mpr ⟨Nat.zero_le _,m.2.1⟩)
  · push Not at h
    have z : rayPiece hw X W i b j x = 0 :=
      sum_eq_zero fun p hp => Set.indicator_of_notMem (h p hp) _
    rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (allCharges_nn _ _ _ _ _)

/-! ### HeightFold -/

def heightBox (hw : ContDiff ℝ ∞ w) (X : ℝ) (i : ℕ) (j : ℤ) (x : ℝ)
    (r : ℕ) (u : Indices (slots r)) :=
  rayPiece hw X (volumeScale (slots r) (extendIndex u)) i
    (sourceCoeff (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff X) j x

theorem ray_integral (hw : ContDiff ℝ ∞ w) (xp : 1 < X) (b : SourcePoint → ℂ) (j : ℤ)
    (hc : ∀ t, |t| ≤ 2*2^i → ‖arcKernel hw X W j t‖ ≤ D)
    (mass : (∑ s ∈ fixedSources (maxSource X (2^i)), ‖b (s,j)‖^2) ≤ fixedLoss X) :
    IntegrableOn (fun y => ‖rayPiece hw X W i b j y‖^2) (Set.Ioc 0 1) ∧
    X * (∫ y in Set.Ioc (0:ℝ) 1, ‖rayPiece hw X W i b j y‖^2) ≤
      D^2 * (4*2^i*(12*(1+log X)^2 * fixedLoss X)) := by
  have x : 0 < X := by linarith
  have fp : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have h := (allCharges_int X (2^i) b j).const_mul (D^2)
  have a : ∀ᵐ y ∂volume.restrict (Set.Ioc (0:ℝ) 1), ‖rayPiece hw X W i b j y‖^2 ≤
      D^2 * allCharges X (2^i) b j y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact ray_major hw xp b j hc ⟨hy.1.le,hy.2⟩
  refine ⟨h.integrableOn.mono' (((rayPiece_measurable hw X W i b j).norm.pow_const 2
    ).aestronglyMeasurable) ?_,?_⟩
  · simpa only [Real.norm_of_nonneg (sq_nonneg _)] using a
  · have g := integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      h.integrableOn a
    have v := setIntegral_le_integral (s:=Set.Ioc (0:ℝ) 1) h
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (allCharges_nn _ _ _ _ _))
    refine (mul_le_mul_of_nonneg_left (g.trans v) x.le).trans ?_
    rw [integral_const_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((allCharges_area xp fp b j).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mass (by positivity))
        (by positivity))) (sq_nonneg _)

def modeFold (hw : ContDiff ℝ ∞ w) (X η : ℝ) (i : ℕ) (j : ℤ) (x : ℝ) :=
  arcFold X η (heightBox hw X i j x)

lemma modeFold_eq (hw : ContDiff ℝ ∞ w) (xp : 1 < X) (η : ℝ) (j : ℤ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) {a : ℕ} (ha : (q,a) ∈ arcList X)
    (t : x ∈ scaleTile X (q,a) i) :
    modeFold hw X η i j x = arcMode q a hw X η (arcOffsetX X (q,a) x) j := by
  have m (r : ℕ) (u : Indices (slots r)) :
      heightBox hw X i j x r u = ∑ s ∈ arcSources q, arcFactor q a s *
        modeCoeff s.2 (oscillatingTest_smooth hw (arcOffsetX X (q,a) x)) X (slots r)
          (extendIndex u) (ingredients (muCut X) r) standardCutoff j := by
    rw [heightBox,ray_value hw xp _ _ _ hx ha t,ray_eq,sum_mul]
    exact sum_congr rfl fun s _ => mul_assoc _ _ _
  simp only [modeFold,arcFold,m,arcMode,combinedMode,kernelColumn,
    mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  have key (r : ℕ) (l : ℂ) :
      l * (∑ u ∈ activeSet (slots r) (depth X) X η, ∑ s ∈ arcSources q, arcFactor q a s *
        modeCoeff s.2 (oscillatingTest_smooth hw (arcOffsetX X (q,a) x)) X (slots r)
          (extendIndex u) (ingredients (muCut X) r) standardCutoff j) =
      ∑ s ∈ arcSources q, arcFactor q a s * (l *
        kernelColumn s.2 (oscillatingTest_smooth hw (arcOffsetX X (q,a) x)) X η standardCutoff r j) := by
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [← mul_sum,kernelColumn,mul_left_comm]
  rw [key,key,key,key]
  simp only [kernelColumn]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

end

section
variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}
variable {i : ℕ} {j : ℤ} {η D x : ℝ}
variable {G C : ℝ}

/-! ### HeightBound -/

def highPrice (X D : ℝ) :=
  (foldCost X)^2 * (D^2 * (4*(12*(1+log X)^2 * fixedLoss X)))

lemma fixedLoss_pos (x : 1 < X) : 0 ≤ fixedLoss X := by
  have u := meanLoss_nonneg x
  have h := sieveConst_pos
  unfold fixedLoss
  positivity

lemma highPrice_pos (x : 1 < X) (D : ℝ) : 0 ≤ highPrice X D := by
  have h := fixedLoss_pos x
  unfold highPrice
  positivity

theorem high_mode (hw : ContDiff ℝ ∞ w) (xp : 8388608 ≤ X) (a : Allowance X (X^(1/2:ℝ)))
    (η : ℝ) (j : ℤ) (i : ℕ) (d : ℝ)
    (hc : ∀ W, 0 < W → W ≤ 3072*X → ∀ t, |t| ≤ 2*2^i →
      ‖arcKernel hw X W j t‖ ≤ d/(j:ℝ)^2) :
    IntegrableOn (fun y => ‖modeFold hw X η i j y‖^2) (Set.Ioc 0 1) ∧
    X * (∫ y in Set.Ioc (0:ℝ) 1, ‖modeFold hw X η i j y‖^2) ≤
      highPrice X d * 2^i / (j:ℝ)^4 := by
  have pp := fixedLoss_pos a.scale
  let D := (d/(j:ℝ)^2)^2 * (4*2^i*(12*(1+log X)^2 * fixedLoss X))
  have z : highPrice X d * 2^i / (j:ℝ)^4 = foldCost X ^ 2 * D := by
    unfold D highPrice
    ring
  rw [z]
  refine arcFold_integral a.scale η (heightBox hw X i j) D (by unfold D; positivity)
    (fun _ _ _ _ => rayPiece_measurable _ _ _ _ _ _) ?_
  intro r hr u m
  have act := (mem_filter.mp m).2
  have fp : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have p := fixed_source_mass (slots_small hr) act a.logsOnly (by linarith [a.budget,a.big])
    xp fp (fun k _ => ingredients_kind _ r k) standardCutoff j
  exact ray_integral hw a.scale _ j
    (hc _ (zero_lt_one.trans_le (volume_one _ _)) act.2) p

lemma high_price_log (g : 0 ≤ G) (cp : 0 < C) :
    LogBound (fun X => (8*(1+log X)) * (4*highPrice X (C*log X^(4*G+80)))) := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have e := (LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l
  have f : LogBound foldCost :=
    (LogBound.const (by norm_num : (0:ℝ) ≤ 1024)).mul (e.pow 10)
  have t : LogBound fixedLoss := (LogBound.const (show
      0 ≤ sieveConst * (8388608+1) * 8388608 by have := sieveConst_pos; positivity)).mul meanLoss_bound
  have p := (LogBound.const cp.le).mul (LogBound.lg.rpow (by positivity : 0 ≤ 4*G+80))
  have u := LogBound.const (by norm_num : (0:ℝ) ≤ 4)
  have d := ((LogBound.const (by norm_num : (0:ℝ) ≤ 12)).mul (l.pow 2)).mul t
  exact e.mul (u.mul ((f.pow 2).mul ((p.pow 2).mul (u.mul d))))

theorem modeFold_summable (hw : ContDiff ℝ ∞ w) (v : RealWindow η w) (xp : 1 < X)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (i : ℕ) : Summable fun j => modeFold hw X η i j x := by
  have m : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  by_cases h : ∃ p ∈ arcList X, x ∈ scaleTile X p i
  · obtain ⟨⟨q,a⟩,hp,t⟩ := h
    have l : 1 ≤ q := (arcList_iff.mp hp).1.1
    let inst : NeZero q := ⟨by omega⟩
    simp_rw [fun j => modeFold_eq hw xp η j m hp t]
    exact (arcMode_sum (by linarith : 0 < X) hw v q a _).summable
  · push Not at h
    have z (j : ℤ) (r : ℕ) (u : Indices (slots r)) : heightBox hw X i j x r u = 0 :=
      sum_eq_zero fun p hp => Set.indicator_of_notMem (h p hp) _
    simp only [modeFold,arcFold,z,sum_const_zero,mul_zero,sub_zero,add_zero]
    exact summable_zero

end

section
variable {X x y : ℝ} {p : ArcIndex} {k : ℕ}

/-! ### CircleCuts -/

def cutHeight (X : ℝ) (p : ArcIndex) (k : ℕ) :=
  if k = 0 then √X / p.1 else (2:ℝ)^(k-1)

def cutPoint (X : ℝ) (p : ArcIndex) (v : ℝ) := (p.2:ℝ)/p.1 + v/X

def circleCuts (X : ℝ) : Finset ℝ :=
  ((arcList X) ×ˢ range (depth X+3)).biUnion fun z =>
    {cutPoint X z.1 (cutHeight X z.1 z.2),cutPoint X z.1 (-cutHeight X z.1 z.2)}

lemma cut_count (xp : 1 < X) : ((circleCuts X).card:ℝ) ≤ 40*X*(1+log X) := by
  unfold circleCuts
  have b (a b : ℝ) : ({a,b} : Finset ℝ).card ≤ 2 :=
    (card_insert_le ..).trans (by simp)
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  refine (Nat.cast_le.mpr (sum_le_sum fun _ _ => b _ _)).trans ?_
  rw [sum_const,smul_eq_mul,card_product,card_range]
  push_cast
  have z := depth_bound xp
  have l := log_pos xp
  have e : (depth X:ℝ) + 3 ≤ 10*(1+log X) := by linarith
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (arc_count xp.le) e (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

lemma cut_mem (xp : 1 < X) (hp : p ∈ arcList X) (hk : k ∈ range (depth X+3))
    (e : |arcOffsetX X p x| = cutHeight X p k) : x ∈ circleCuts X := by
  refine mem_biUnion.mpr ⟨(p,k),mem_product.mpr ⟨hp,hk⟩,?_⟩
  change x ∈ ({cutPoint X p (cutHeight X p k),cutPoint X p (-cutHeight X p k)} : Finset ℝ)
  have h : x = cutPoint X p (arcOffsetX X p x) := by
    unfold cutPoint arcOffsetX
    rw [mul_div_cancel_left₀ _ (by linarith : X ≠ 0)]
    ring
  rcases le_total 0 (arcOffsetX X p x) with a|a
  · rw [abs_of_nonneg a] at e
    exact mem_insert.mpr (.inl (by rwa [← e]))
  · rw [abs_of_nonpos a] at e
    exact mem_insert.mpr (.inr (mem_singleton.mpr (by rwa [← e,neg_neg])))

lemma cut_test (xy : x ≤ y) {f : ℝ → ℝ} (c : Continuous f) {v : ℝ}
    (no : ∀ z ∈ Set.Icc x y, f z ≠ v) :
    (f x ≤ v ↔ f y ≤ v) ∧ (v ≤ f x ↔ v ≤ f y) := by
  have u : ¬ (f x ≤ v ∧ v ≤ f y) := by
    intro h
    obtain ⟨z,m,e⟩ := intermediate_value_Icc xy c.continuousOn h
    exact no z m e
  have w : ¬ (f y ≤ v ∧ v ≤ f x) := by
    intro h
    obtain ⟨z,m,e⟩ := intermediate_value_Icc' xy c.continuousOn h
    exact no z m e
  exact ⟨⟨fun h => (lt_of_not_ge fun a => u ⟨h,a⟩).le,
    fun h => (lt_of_not_ge fun a => w ⟨h,a⟩).le⟩,
    ⟨fun h => (lt_of_not_ge fun a => w ⟨a,h⟩).le,
    fun h => (lt_of_not_ge fun a => u ⟨a,h⟩).le⟩⟩

end

section
variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}
variable {i : ℕ} {j : ℤ} {η D x : ℝ}
variable {G C : ℝ}

/-! ### HighCut -/

theorem high_at_scale (hw : ContDiff ℝ ∞ w) (v : RealWindow η w)
    (xp : 8388608 ≤ X) (a : Allowance X (X^(1/2:ℝ)))
    (l : 1 ≤ log X) (bp : 0 < B) (i : ℕ)
    (hc : ∀ W F t : ℝ, 0 < W → W ≤ 3072*X → 1 ≤ F → |t| ≤ 2*F →
        ∀ j : ℤ, (windowHeight X F B:ℝ) < |(j:ℝ)| →
          ‖arcKernel hw X W j t‖ ≤ D / (j:ℝ)^2) :
    ∃ H : ℝ → ℝ, IntegrableOn H (Set.Ioc 0 1) ∧
    (∀ x ∈ Set.Ioc (0:ℝ) 1, ‖∑' j : ArcOutside (windowHeight X (2^i) B),
        modeFold hw X η i j x‖^2 ≤ H x) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, H x) ≤ 4*highPrice X D / log X^B := by
  let F := (2:ℝ)^i
  let J := windowHeight X F B
  have f : 1 ≤ F := one_le_pow₀ (by norm_num)
  have p := one_le_rpow l bp.le
  have u : F * log X^B ≤ (J:ℝ) := Nat.le_ceil _
  have k := (one_le_mul_of_one_le_of_one_le f p).trans u
  have jp : 1 ≤ J := by exact_mod_cast k
  have dp := highPrice_pos a.scale D
  have m (j : ℤ) (hj : j ∉ Icc (-(J:ℤ)) (J:ℤ)) := by
    have jl : (J:ℤ) < |j| := lt_of_not_ge fun le => hj (mem_Icc.mpr (_root_.abs_le.mp le))
    have jr : (J:ℝ) < |(j:ℝ)| := by exact_mod_cast jl
    exact high_mode hw xp a η j i D fun W wp wu t tu => hc W F t wp wu f tu j jr
  obtain ⟨H,ih,th,bd⟩ := arc_tail_sum (h:=modeFold hw X η i) jp (by linarith : 0 < X)
    (show 0 ≤ highPrice X D * F by positivity)
    (fun x hx => (modeFold_summable hw v a.scale hx i).subtype _)
    (fun j hj => (m j hj).1) (fun j hj => (m j hj).2)
  refine ⟨H,ih,th,bd.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  rw [← mul_assoc, mul_assoc (4 * _)]
  exact mul_le_mul_of_nonneg_left (u.trans (le_self_pow₀ k (by decide : 2 ≠ 0))) (by positivity)

/-! ### HighTotal -/

/-- The cost of all denominators, boxes and scales is fixed before we pick B. -/
theorem gauss_high (gp : 0 ≤ G) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
    ∃ H : ℝ → ℝ, IntegrableOn H (Set.Ioc 0 1) ∧
      (∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ (q a i : ℕ) [NeZero q], (q,a) ∈ arcList X →
        x ∈ scaleTile X (q,a) i →
        ‖arcHigh q a (primeCutoff_smooth (primeWidth X G)) X (primeWidth X G)
          (arcOffsetX X (q,a) x) (2^i) B‖^2 ≤ H x) ∧
      X*(∫ x in Set.Ioc (0:ℝ) 1, H x) ≤ log X^(-G-10) := by
  obtain ⟨C,cp,hc⟩ := prime_kernel_high
  obtain ⟨A,ap,hA⟩ := high_price_log gp cp
  let B := A+G+10
  have bp : 0 < B := by unfold B; positivity
  refine ⟨B,bp,?_⟩
  filter_upwards [hc G gp B bp,hA,eventually_ge_atTop 8388608,primeWidth_bounds gp,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventuallyAllowance (δ:=1/2) (by norm_num) le_rfl] with X h m xp w l a
  let D := C*log X^(4*G+80)
  let η := primeWidth X G
  choose H ih th bd using fun i => high_at_scale (primeCutoff_smooth η)
    (primeCutoff_window w.1 w.2.1) xp a l bp i h
  obtain ⟨ihs,hi⟩ := gauss_integral_sum (X:=X) (range (depth X+1)) H
    (4*highPrice X D/log X^B) (fun i _ => ⟨ih i,bd i⟩)
  refine ⟨_,ihs,?_,hi.trans ?_⟩
  · intro x hx q a' i inst ha t
    have r := th i x hx
    simp_rw [fun j => modeFold_eq (primeCutoff_smooth η) a.scale η j ⟨hx.1.le,hx.2⟩ ha t] at r
    exact r.trans (single_le_sum (f:=fun j => H j x)
      (fun j _ => (sq_nonneg _).trans (th j x hx)) (tile_index a.scale.le ha t))
  · rw [card_range,Nat.cast_add,Nat.cast_one,← mul_div_assoc]
    have lp := log_pos a.scale
    have hp := highPrice_pos a.scale D
    calc
      _ ≤ (8*(1+log X))*(4*highPrice X D)/log X^B := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (depth_bound a.scale) (by positivity : 0 ≤ 4*highPrice X D))
          (by positivity : 0 ≤ log X^B)
      _ ≤ log X^A/log X^B := div_le_div_of_nonneg_right m.2 (by positivity)
      _ = _ := by rw [← rpow_sub lp]; congr 1; unfold B; ring

end

section
variable {X G B δ θ ν σ A C : ℝ}

/-! ### CircleError -/

/-- Combine the two frequency errors with the smoothing and nonunit cost.
    Everything is integrated on the same fundamental domain. -/
theorem circle_error (r : GaussReduction X G B δ θ ν σ A C)
    (H S : ℝ → ℝ) (ih : IntegrableOn H (Set.Ioc 0 1)) (is' : IntegrableOn S (Set.Ioc 0 1))
    (hn : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 ≤ H x) (sn : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 ≤ S x)
    (hb : X*(∫ x in Set.Ioc (0:ℝ) 1, H x) ≤ log X^(-G-10))
    (sb : X*(∫ x in Set.Ioc (0:ℝ) 1, S x) ≤ log X^(-G-10)) :
    ∃ b : ℝ → ℝ, (∀ x, 0 ≤ b x) ∧
      IntegrableOn (fun x => b x^2) (Set.Ioc 0 1) ∧
      X*(∫ x in Set.Ioc (0:ℝ) 1, b x^2) ≤ 18 * log X^(-G-10) ∧
      ∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ h s : ℝ, h^2 ≤ H x → s^2 ≤ S x →
        gaussFront X (primeWidth X G) x + h + s ≤ b x := by
  let f := gaussFront X (primeWidth X G)
  let D := fun x => 3*(f x^2+H x+S x)
  have cn : Continuous f := (smooth_delta_continuous X _).add continuous_const
  have fi : IntegrableOn (fun x => f x^2) (Set.Ioc (0:ℝ) 1) :=
    (cn.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have di : IntegrableOn D (Set.Ioc (0:ℝ) 1) := ((fi.add ih).add is').const_mul 3
  have en : (fun x => (√(D x))^2) =ᵐ[volume.restrict (Set.Ioc (0:ℝ) 1)] D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
      (add_nonneg (add_nonneg (sq_nonneg _) (hn x hx)) (sn x hx)))
  refine ⟨fun x => √(D x),fun _ => sqrt_nonneg _,di.congr en.symm,?_,?_⟩
  · rw [integral_congr_ae en]
    unfold D
    have fi' : IntegrableOn (fun x => f x^2 + H x) (Set.Ioc (0:ℝ) 1) := fi.add ih
    rw [integral_const_mul,integral_add fi' is',integral_add fi ih]
    have h := r.front
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    change X * (∫ x in Set.Ioc (0:ℝ) 1, f x^2) ≤ _ at h
    linarith
  · intro x _ h s hh hs
    apply le_sqrt_of_sq_le
    change (f x + h + s)^2 ≤ 3*(f x^2+H x+S x)
    nlinarith [sq_nonneg (f x-h),sq_nonneg (f x-s),sq_nonneg (h-s)]

end

section
variable {X x η B σ : ℝ} {q a i : ℕ} [NeZero q]

/-! ### CircleParts -/

abbrev ArcFunction := ∀ (q _a : ℕ) [NeZero q], ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ

def circlePart (g : ArcFunction) (X η B σ x : ℝ) : ℝ :=
  ∑ p ∈ arcList X, ∑ k ∈ range (depth X+1),
    (scaleTile X p k).indicator (fun y =>
      if h : NeZero p.1 then
        ‖@g p.1 p.2 h X η (arcOffsetX X p y) (2^k) B σ‖
      else 0) x

lemma circlePart_on (g : ArcFunction) (xp : 1 < X) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hp : (q,a) ∈ arcList X) (t : x ∈ scaleTile X (q,a) i) :
    circlePart g X η B σ x =
      ‖g q a X η (arcOffsetX X (q,a) x) (2^i) B σ‖ := by
  unfold circlePart
  rw [sum_eq_single_of_mem (q,a) hp]
  · rw [sum_eq_single_of_mem i (tile_index xp.le hp t)]
    · rw [Set.indicator_of_mem t,dite_eq_left (show NeZero (q,a).1 from inferInstanceAs (NeZero q))]
    · intro k _ ne
      exact Set.indicator_of_notMem (fun b => ne (tile_unique xp.le hx hp t hp b).2) _
  · intro p m ne
    exact sum_eq_zero fun k _ =>
      Set.indicator_of_notMem (fun b => ne (tile_unique xp.le hx hp t m b).1) _

lemma circlePart_measurable (g : ArcFunction) (X η B σ : ℝ)
    (mg : ∀ (q a : ℕ) [NeZero q], ∀ F : ℝ, Measurable (fun t => g q a X η t F B σ)) :
    Measurable (circlePart g X η B σ) := by
  refine measurable_fun_sum _ fun p _ => measurable_fun_sum _ fun k _ => ?_
  refine Measurable.indicator ?_ (tile_measurable _ _ _)
  split_ifs with h
  · exact ((@mg p.1 p.2 h (2^k)).comp
      (show Measurable (arcOffsetX X p) by unfold arcOffsetX; fun_prop)).norm
  · exact measurable_const

theorem chosen_measurable (X η B σ : ℝ) :
    Measurable (circlePart arcChosenSum X η B σ) := by
  refine circlePart_measurable _ _ _ _ _ fun q a inst F => ?_
  apply arcFold_measurable
  intro r _ u _
  unfold arcPickedAt arcBoxAt arcWindow
  exact measurable_fun_sum _ fun z _ =>
    (continuous_const.mul (continuous_kernel _ _ _ _)).measurable

theorem other_measurable (X η B σ : ℝ) :
    Measurable (circlePart arcOtherSum X η B σ) := by
  refine circlePart_measurable _ _ _ _ _ fun q a inst F => ?_
  apply arcFold_measurable
  intro r _ u _
  unfold arcLeftAt arcRest arcResponse
  exact measurable_fun_sum _ fun _ _ => measurable_fun_sum _ fun _ _ =>
    measurable_fun_sum _ fun _ _ => (continuous_const.mul (continuous_kernel _ _ _ _)).measurable

end

section
variable {X G B δ θ ν σ A C : ℝ}

/-! ### ImprovedCircle -/

def circleChosen (X G B σ : ℝ) := circlePart arcChosenSum X (primeWidth X G) B σ
def circleOther (X G B σ : ℝ) := circlePart arcOtherSum X (primeWidth X G) B σ

/-- Simultaneous estimates on the actual prime polynomial and one common choice
    of coefficients. No kernel bounds or distribution estimates are hypotheses. -/
theorem improvedCircle (g : 0 ≤ G) (t : θ < 1/2) :
    ∃ B ν δ σ A C : ℝ, 0 < B ∧ max θ (2/5) < ν ∧ ν < 1/2 ∧ θ < (ν+θ)/2 ∧
      0 < δ ∧ 0 < σ ∧ 1 ≤ A ∧ 0 ≤ C ∧
      ∀ᶠ X : ℝ in atTop, GaussReduction X G B δ θ ν σ A C ∧
        ∃ b : ℝ → ℝ, (∀ x, 0 ≤ b x) ∧
        IntegrableOn (fun x => b x^2) (Set.Ioc 0 1) ∧
        X*(∫ x in Set.Ioc (0:ℝ) 1, b x^2) ≤ 18 * log X^(-G-10) ∧
        ∀ x ∈ Set.Ioc (0:ℝ) 1,
          ‖primeWave X x‖ ≤ b x + circleChosen X G B σ x + circleOther X G B σ x := by
  obtain ⟨B,bp,p⟩ := gauss_high g
  obtain ⟨ν,δ,σ,A,C,h,n,v,dp,sp,ap,cp,j⟩ := improvedGauss g bp.le t
  refine ⟨B,ν,δ,σ,A,C,bp,h,n,v,dp,sp,ap,cp,?_⟩
  filter_upwards [j,p,gauss_tiny g bp.le] with X r hh sh
  obtain ⟨H,ih,th,bh⟩ := hh
  obtain ⟨S,is',ts,bs⟩ := sh
  have pos (x : ℝ) (hx : x ∈ Set.Ioc (0:ℝ) 1) : 0 ≤ H x ∧ 0 ≤ S x := by
    obtain ⟨q,a,i,inst,hp,_,u,_⟩ := r.cover ⟨hx.1.le,hx.2⟩
    exact ⟨(sq_nonneg _).trans (th x hx q a i hp u),(sq_nonneg _).trans (ts x hx q a i hp u)⟩
  obtain ⟨b,nn,ib,cb,f⟩ := circle_error r H S ih is' (fun x hx => (pos x hx).1)
    (fun x hx => (pos x hx).2) bh bs
  refine ⟨r,b,nn,ib,cb,?_⟩
  intro x hx
  have m : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  obtain ⟨q,a,i,inst,hp,_,u,d⟩ := r.cover m
  unfold circleChosen circleOther
  rw [circlePart_on _ r.scale m hp u,circlePart_on _ r.scale m hp u,add_assoc]
  exact le_trans d (add_le_add_left (f x hx _ _ (th x hx q a i hp u) (ts x hx q a i hp u)) _)

end

section

/-! ### ActualUnitBand -/

/-- Unit scale of the fourth moment with the chosen width and the actual cutoff.
    The same D works simultaneously for all five families and every active box. -/
theorem actual_unit_band :
    ∃ D : ℝ, 0 < D ∧ ∀ {X G B δ θ ν σ A C : ℝ},
    GaussReduction X G B δ θ ν σ A C →
      ∀ r : ℕ, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X (primeWidth X G),
        arcRestTotal (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
          X 1 B σ (arcKernel (primeCutoff_smooth (primeWidth X G)) X
            (volumeScale (slots r) (extendIndex u)))
          (volume.restrict (Set.Icc (-2:ℝ) 2)) ≤
        arcLoss X (4 * arcLowCost (D / primeWidth X G ^ 2) ^ 4) *
          (log X ^ C * X^(-(ν+θ)/2)) := by
  obtain ⟨D,dp,d⟩ := prime_arc_two
  refine ⟨D,dp,?_⟩
  intro X G B δ θ ν σ A C h r hr u m
  have b := h.boxes (F:=1) le_rfl (one_le_rpow h.scale.le (by norm_num))
    (primeWidth X G) hr u m
  have w := (mem_filter.mp m).2.2
  obtain ⟨p⟩ := d X _ _ (zero_lt_one.trans h.scale)
    (zero_lt_one.trans_le (volume_one _ _)) w h.width.1 h.width.2
  exact b.arc_unit h.scale (primeCutoff_smooth _) p w

/-! ### CircleShift -/

def periodPoint (x : ℝ) := x + ((1-⌈x⌉ : ℤ):ℝ)
def circleWrap (h : ℝ → ℝ) (x : ℝ) := h (periodPoint x)

lemma periodPoint_mem (x : ℝ) : periodPoint x ∈ Set.Ioc (0:ℝ) 1 := by
  unfold periodPoint
  push_cast
  exact ⟨by linarith [Int.ceil_lt_add_one x],by linarith [Int.le_ceil x]⟩

lemma periodPoint_self {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) : periodPoint x = x := by
  have e : ⌈x⌉ = 1 := Int.ceil_eq_iff.mpr (by simpa using hx)
  simp [periodPoint,e]

lemma circleWrap_measurable {h : ℝ → ℝ} (hm : Measurable h) : Measurable (circleWrap h) :=
  hm.comp (show Measurable periodPoint by unfold periodPoint; fun_prop)

lemma circleWrap_periodic (h : ℝ → ℝ) : Function.Periodic (circleWrap h) 1 := by
  intro x
  unfold circleWrap periodPoint
  rw [Int.ceil_add_one]
  push_cast
  congr 1
  ring

lemma primeWave_shift (X x : ℝ) (n : ℤ) :
    primeWave X (x+n) = primeWave X x := by
  unfold primeWave harmonicSum
  exact sum_congr rfl fun i _ => by
    rw [mul_add,← Int.cast_mul,e_add_int]

lemma circlePart_nonneg (g : ArcFunction) (X η B σ x : ℝ) :
    0 ≤ circlePart g X η B σ x := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Set.indicator_nonneg (fun _ _ => by split <;> positivity) _

def circleR (X G B σ x : ℝ) :=
  min (‖primeWave X x‖^2) (circleWrap (circleOther X G B σ) x ^ 2)

lemma circleR_measurable (X G B σ : ℝ) : Measurable (circleR X G B σ) :=
  (show Continuous (fun x => ‖primeWave X x‖^2) by
    simp_rw [primeWave_eq]; unfold e; fun_prop).measurable.min
    ((circleWrap_measurable (other_measurable X (primeWidth X G) B σ)).pow_const 2)

lemma circle_square {X G B σ : ℝ} {b : ℝ → ℝ}
    (p : ∀ x ∈ Set.Ioc (0:ℝ) 1,
      ‖primeWave X x‖ ≤ b x + circleChosen X G B σ x + circleOther X G B σ x)
    (x : ℝ) :
    ‖primeWave X x‖^2 ≤ 3 * (circleWrap b x ^ 2 +
      circleWrap (circleChosen X G B σ) x ^ 2 + circleR X G B σ x) := by
  let y := periodPoint x
  have h := p y (periodPoint_mem x)
  rw [show primeWave X y = primeWave X x from primeWave_shift X x _] at h
  let c := circleChosen X G B σ y
  let d := circleOther X G B σ y
  change ‖primeWave X x‖^2 ≤ 3 * (b y^2 + c^2 + min (‖primeWave X x‖^2) (d^2))
  rcases le_total (‖primeWave X x‖^2) (d^2) with l|l
  · rw [min_eq_left l]
    nlinarith [sq_nonneg (b y),sq_nonneg c,sq_nonneg ‖primeWave X x‖]
  · rw [min_eq_right l]
    have h' : ‖primeWave X x‖^2 ≤ (b y+c+d)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith only [h',sq_nonneg (b y-c),sq_nonneg (b y-d),sq_nonneg (c-d)]

end

section
variable {q d : ℕ} {X T r x t : ℝ}

/-! ### MinorSet -/

/-- All integer translates are included by ranging over all signed numerators. -/
def minorAway (d : ℕ) (T r : ℝ) :=
  {x : ℝ | ∀ l : ℕ, 1 ≤ l → (l:ℝ) ≤ T → ∀ h : ℤ,
      r < |x - (h:ℝ)/(d*l)|}

def minorSet (X T : ℝ) (d : ℕ) := minorAway d T (T/X)

lemma minor_measurable (d : ℕ) (T r : ℝ) : MeasurableSet (minorAway d T r) := by
  simp only [minorAway,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (by fun_prop)

lemma minor_mono (qp : 0 < q) (dvd : d ∣ q) :
    minorAway q T r ⊆ minorAway d T r := by
  obtain ⟨k,rfl⟩ := dvd
  have dk := Nat.pos_of_mul_pos_right qp
  have dd := Nat.pos_of_mul_pos_left qp
  intro y hy l hl lt' h
  have eq : (h:ℝ)/(d*l) = ((h*k:ℤ):ℝ)/(((d*k:ℕ):ℝ)*l) := by
    push_cast
    field_simp
  rw [eq]
  exact hy l hl lt' _

lemma minor_add (p : 0 < d) (hx : x ∈ minorAway d T r) (a : ℤ) :
    x + (a:ℝ)/d ∈ minorAway d T r := by
  intro l hl lt' h
  have eq : x + (a:ℝ)/d - (h:ℝ)/(d*l) = x - ((h-a*l:ℤ):ℝ)/(d*l) := by
    push_cast
    field_simp
    ring
  rw [eq]
  exact hx l hl lt' _

lemma minor_add_iff (p : 0 < d) (a : ℤ) :
    x + (a:ℝ)/d ∈ minorAway d T r ↔ x ∈ minorAway d T r := by
  refine ⟨fun h => ?_, fun h => minor_add p h a⟩
  simpa only [Int.cast_neg,neg_div,add_neg_cancel_right] using minor_add p h (-a)

lemma minor_half (hx : x ∈ minorSet X T d) (u : |t| ≤ T/(2*X)) :
    x+t ∈ minorAway d T (T/(2*X)) := by
  intro l hl lt' h
  have a := hx l hl lt' h
  have m : T/X = 2*(T/(2*X)) := by ring
  rw [m] at a
  have b := abs_sub (x+t-(h:ℝ)/(d*l)) t
  rw [show x+t-(h:ℝ)/(d*l)-t = x-(h:ℝ)/(d*l) by ring] at b
  linarith

end

section

/-! ### CircleGoals -/

/-- Period one has mass one. Here d is the reduced denominator of the shift,
    and θ is reserved for the distribution level. -/
def minorForm (X θ T t : ℝ) (U V : ℝ → ℝ) :=
  X * ∑ d ∈ moduli X θ, ∑ a ∈ range d with a.Coprime d,
    (tau d)⁻¹ * ∫ x in Set.Ioc (0:ℝ) 1 ∩ minorSet X T d, U x * V (x + (a:ℝ)/d + t)

def primeSquare (X x : ℝ) := ‖primeWave X x‖^2

theorem minor_integrable (X T t : ℝ) (d a : ℕ) :
    IntegrableOn (fun x => primeSquare X x * primeSquare X (x + (a:ℝ)/d + t))
      (Set.Ioc (0:ℝ) 1 ∩ minorSet X T d) := by
  have p : Continuous (primeSquare X) := by
    unfold primeSquare
    simp_rw [primeWave_eq]
    unfold e
    fun_prop
  have h : Continuous (fun x => primeSquare X x * primeSquare X (x + (a:ℝ)/d + t)) :=
    p.mul (p.comp (show Continuous (fun x : ℝ => x+(a:ℝ)/d+t) by fun_prop))
  exact h.integrableOn_Icc.mono_set (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self)

/-- 式 (2)，由第 25 章的 minor_unconditional 证明。先选 P，后选 X 和调制频率。 -/
def MinorGoal (θ G P : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, let T := log X^P; ∀ t : ℝ, |t| ≤ T/(2*X) →
      minorForm X θ T t (primeSquare X) (primeSquare X) ≤ C * log X^(-G)

/-- Modulation acts on the residue-constrained column. For N in rows X
    the cutoff 0 < n,N-n ≤ 2X is automatic on positive summands. -/
def fullLambda (N q a : ℕ) (t : ℝ) :=
  ∑ n ∈ Icc 1 N with n ≡ a [MOD q],
    (ArithmeticFunction.vonMangoldt n:ℂ) * (ArithmeticFunction.vonMangoldt (N-n):ℂ) *
    e (t*n)

def fullPrediction (N q : ℕ) (t : ℝ) :=
  ((singular N / admissibleCount N q : ℝ):ℂ) * ∫ y in (0:ℝ)..N, e (t*y)

def fullErrors (t : ℝ) (_X : ℝ) (N q : ℕ) (d : ℝ) : Prop :=
  ∀ a, admissible N q a → ‖fullLambda N q a t - fullPrediction N q t‖ ≤ d

/-- 全长调制行界。常数对 t 一致，逐行的误差界允许依赖 t。见第 29 章 full_distribution。 -/
def FullRowGoal (θ A b P : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ log X^P/(2*X) →
    rowEstimate (fullErrors t) X θ b (C*X/log X^(A+2))

end

section
variable {X x y : ℝ} {p : ArcIndex} {i : ℕ}

/-! ### StableTiles -/

/-- All changes of the first valid fraction and of its dyadic scale
    are confined to the same explicit set of cuts. -/
theorem tile_stable (xp : 1 < X) (hp : p ∈ arcList X) (hi : i ∈ range (depth X+1))
    (xy : x ≤ y) (no : ∀ z ∈ Set.Icc x y, z ∉ circleCuts X) :
    x ∈ scaleTile X p i ↔ y ∈ scaleTile X p i := by
  have test (a) (ha : a ∈ arcList X) (k) (hk : k ∈ range (depth X+3)) :=
    cut_test xy (f:=fun z => |arcOffsetX X a z|) (by unfold arcOffsetX; fun_prop)
      (v:=cutHeight X a k) (fun z hz h => no z hz (cut_mem xp ha hk h))
  have r (a) (ha : a ∈ arcList X) : x ∈ arcRegion X a ↔ y ∈ arcRegion X a := by
    have l : 0 < (a.1:ℝ) := Nat.cast_pos.mpr (arcList_iff.mp ha).1.1
    simpa [arcRegion,cutHeight,le_div_iff₀ l] using
      (test a ha 0 (mem_range.mpr (by omega))).1
  have f : x ∈ firstArc X p ↔ y ∈ firstArc X p := by
    rw [firstArc_iff,firstArc_iff,r p hp]
    exact and_congr_right fun _ =>
      ⟨fun a z hz w => a z hz ((r z hz).mpr w),fun a z hz w => a z hz ((r z hz).mp w)⟩
  have s (k : ℕ) (hk : k ≤ i+1) :
      (2:ℝ)^k ≤ max 1 |arcOffsetX X p x| ↔ (2:ℝ)^k ≤ max 1 |arcOffsetX X p y| := by
    have m := mem_range.mp hi
    have j := (test p hp (k+1) (mem_range.mpr (by omega))).2
    rw [le_max_iff,le_max_iff]
    exact or_congr_right (by simpa [cutHeight] using j)
  simp only [scaleTile,Set.mem_inter_iff,Set.mem_ofPred_eq,f,← not_le,
    s i (by omega),s (i+1) le_rfl]

end

end GoldbachReview
end
