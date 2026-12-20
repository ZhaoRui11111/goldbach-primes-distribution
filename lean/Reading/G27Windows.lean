import G21MajorArcs

/-! # 27　区间逼近

同一组 Fejér 系数同时逼近同余类上的离散和与主项的实积分。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace GoldbachReview

open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

section
open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

/-! ### FejerBasic -/

def FejerFreq (R : ℕ) : Finset ℤ := Icc (-(R:ℤ)) (R:ℤ)

def FejerPoly (X : ℝ) (R : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ FejerFreq R, c j * e ((j:ℝ)/(4*X)*x)

lemma fejer_frequency {T : ℝ} (xp : 0 < X) (rt : (R:ℝ) ≤ T) (hj : j ∈ FejerFreq R) :
    |(j:ℝ)/(4*X)| ≤ T/(2*X) := by
  have p : |(j:ℝ)| ≤ (R:ℝ) := by
    have h : |j| ≤ (R:ℤ) := _root_.abs_le.mpr (mem_Icc.mp hj)
    exact_mod_cast h
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<4*X),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [abs_nonneg (j:ℝ)]

lemma fejer_poly_cont (X : ℝ) (R : ℕ) (c : ℤ → ℂ) : Continuous (FejerPoly X R c) := by
  unfold FejerPoly e
  fun_prop

/-! ### FejerWeights -/

lemma fejer_half_sum (rp : 1 ≤ R) (S : Finset ℤ) (h : S ⊆ FejerFreq R)
    (inj : Set.InjOn Int.natAbs (S:Set ℤ)) :
    (∑ j ∈ S, 2/(1+|(j:ℝ)|)) ≤ 2+2*(1+log R) := by
  have ri : 1 ≤ (R:ℝ) := by exact_mod_cast rp
  have sub : S.image Int.natAbs ⊆ insert 0 (Icc 1 R) := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have a := mem_Icc.mp (h hj)
    rw [mem_insert,mem_Icc]
    omega
  have v : (∑ n ∈ Icc 1 R, 1/(n:ℝ)) ≤ 1+log R := by
    simpa using major_harmonic ri R le_rfl 0
  calc
    _ = ∑ n ∈ S.image Int.natAbs, 2/(1+(n:ℝ)) := by
      rw [sum_image inj]
      refine sum_congr rfl fun i _ => ?_
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      simp
    _ ≤ ∑ n ∈ insert 0 (Icc 1 R), 2/(1+(n:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      rw [sum_insert (by simp : (0:ℕ) ∉ Icc 1 R),Nat.cast_zero,add_zero,div_one]
      refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left v (by norm_num)))
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have p : 0 < (i:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hi).1
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left (by norm_num) p (by linarith)

theorem fejer_weight_sum (rp : 1 ≤ R) :
    (∑ j ∈ FejerFreq R, 2/(1+|(j:ℝ)|)) ≤ 10*(1+log R) := by
  rw [← sum_filter_add_sum_filter_not (FejerFreq R) (fun j => 0 ≤ j)]
  refine (add_le_add (fejer_half_sum rp _ (filter_subset _ _) ?_)
    (fejer_half_sum rp _ (filter_subset _ _) ?_)).trans ?_
  rotate_left 2
  · linarith [log_nonneg (by exact_mod_cast rp : 1 ≤ (R:ℝ))]
  all_goals
    intro i hi k hk e
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hk).2
    omega

end

section
open Real Filter
open LixiangAnalyticNumberTheory.SieveMethods (e)
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

/-! ### FejerCore -/

def fejerIndices (R : ℕ) := Ioc 0 R

def fejerCore (R : ℕ) (x : ℝ) :=
  ‖harmonicSum (fejerIndices R) Nat.cast (fun _ => 1) x‖^2 / R

lemma fejerCore_nonneg (R : ℕ) (x : ℝ) : 0 ≤ fejerCore R x := by
  unfold fejerCore
  positivity

lemma fejerCore_cont (R : ℕ) : Continuous (fejerCore R) := by
  unfold fejerCore harmonicSum e
  fun_prop

lemma fejerCore_mass (rp : 1 ≤ R) :
    ∫ x in Set.Icc (-(1/2:ℝ)) (1/2), fejerCore R x = 1 := by
  have t := harmonic_parseval (fejerIndices R) (freq:=Nat.cast)
    (show Function.Injective (Nat.cast : ℕ → ℤ) from Nat.cast_injective) (fun _ => 1) (-(1/2))
  rw [show -(1/2:ℝ)+1 = 1/2 by norm_num] at t
  simp only [fejerIndices,norm_one,one_pow,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul,mul_one] at t
  unfold fejerCore fejerIndices
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ)≤1/2),
    intervalIntegral.integral_div,t,div_self (by positivity)]

open LixiangAnalyticNumberTheory.ExponentialSums (distToInt norm_sum_Ioc_e_le_inv_two_dist
  distToInt_pos_iff distToInt_neg distToInt_eq_min)

lemma fejer_dist (h : |x| ≤ 1/2) : distToInt x = |x| := by
  have t {y : ℝ} (a : 0 ≤ y) (b : y ≤ 1/2) : distToInt y = y := by
    rw [distToInt_eq_min,Int.fract_eq_self.mpr ⟨a,by linarith⟩,min_eq_left (by linarith)]
  rcases le_total 0 x with p|p
  · rw [abs_of_nonneg p] at h ⊢
    exact t p h
  · rw [abs_of_nonpos p] at h ⊢
    rw [← distToInt_neg]
    exact t (neg_nonneg.mpr p) h

lemma fejerCore_decay (R : ℕ) (p : 0 < |x|) (h : |x| ≤ 1/2) :
    fejerCore R x ≤ (1 / (2*|x|))^2 / R := by
  have l : 0 < distToInt x := by rwa [fejer_dist h]
  have v := norm_sum_Ioc_e_le_inv_two_dist x ((distToInt_pos_iff x).mp l) 0 R
  rw [zero_add,fejer_dist h] at v
  unfold fejerCore harmonicSum fejerIndices
  simp only [Int.cast_natCast,one_mul]
  rw [show (fun i : ℕ => e ((i:ℝ)*x)) = fun i : ℕ => e (x*i) from
    funext fun i => by rw [mul_comm]]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) v 2) (by positivity)

end

section
open Real Filter LixiangAnalyticNumberTheory.SieveMethods
variable {X L a b x y : ℝ} {R q N : ℕ} {j : ℤ} {I : Set ℝ}

/-! ### FejerExpansion -/

def fejerPairs (R : ℕ) (j : ℤ) :=
  (fejerIndices R ×ˢ fejerIndices R).filter fun p => (p.1:ℤ) - p.2 = j

def fejerTint (R : ℕ) (j : ℤ) := ((fejerPairs R j).card:ℝ)/R

lemma fejerTint_bound (R : ℕ) (j : ℤ) : 0 ≤ fejerTint R j ∧ fejerTint R j ≤ 1 := by
  have p : (fejerPairs R j).card ≤ (fejerIndices R).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro n hn
      exact (mem_product.mp (mem_filter.mp hn).1).1
    · intro n hn m hm eq
      have a := (mem_filter.mp hn).2
      have b := (mem_filter.mp hm).2
      exact Prod.ext eq (by omega)
  simp only [fejerIndices,Nat.card_Ioc,tsub_zero] at p
  unfold fejerTint
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast p) (by positivity)⟩

theorem fejerCore_expand (R : ℕ) (x : ℝ) :
    (fejerCore R x:ℂ) = ∑ j ∈ FejerFreq R, (fejerTint R j:ℂ) * e (j*x) := by
  let S := fejerIndices R
  let Z := fun p : ℕ × ℕ => (p.1:ℤ)-p.2
  have m : ∀ p ∈ S ×ˢ S, Z p ∈ FejerFreq R := by
    intro p hp
    obtain ⟨u,v⟩ := mem_product.mp hp
    have a := (mem_Ioc.mp u).2
    have b := (mem_Ioc.mp v).2
    rw [FejerFreq,mem_Icc]
    unfold Z
    omega
  have h := harmonic_square S (Nat.cast : ℕ → ℤ) (fun _ => 1) x
  simp only [map_one,one_mul] at h
  unfold fejerCore
  rw [Complex.ofReal_div,h,← sum_product' (f:=fun i k : ℕ => e (((i:ℤ)-k:ℤ)*x)),
    ← sum_fiberwise_of_maps_to m,sum_div]
  refine sum_congr rfl fun j _ => ?_
  have t : (∑ p ∈ fejerPairs R j, e ((Z p:ℝ)*x)) =
      ∑ _p ∈ fejerPairs R j, e (j*x) := by
    refine sum_congr rfl fun p hp => ?_
    rw [show Z p = j from (mem_filter.mp hp).2]
  change (∑ p ∈ fejerPairs R j, e ((Z p:ℝ)*x)) / _ = _
  rw [t,sum_const,nsmul_eq_mul,fejerTint]
  push_cast
  ring

/-! ### FejerEnvelope -/

def fejerCap (R : ℕ) := (Set.Icc (-(1/2:ℝ)) (1/2)).indicator (fejerCore R)
def fejerRay (R : ℕ) := (Set.Ioi (1/√(R:ℝ))).indicator (fun t => t^(-(2:ℝ))/R)
def fejerEnv (R : ℕ) (t : ℝ) := fejerRay R t + fejerRay R (-t)

lemma fejerCap_nonneg (R : ℕ) (x : ℝ) : 0 ≤ fejerCap R x :=
  Set.indicator_nonneg (fun y _ => fejerCore_nonneg R y) x

lemma fejerRay_nonneg (R : ℕ) (x : ℝ) : 0 ≤ fejerRay R x := by
  unfold fejerRay
  apply Set.indicator_nonneg
  intro t ht
  have p := (by positivity : 0 ≤ 1/√(R:ℝ)).trans_lt (Set.mem_Ioi.mp ht)
  positivity

lemma fejerEnv_nonneg (R : ℕ) (x : ℝ) : 0 ≤ fejerEnv R x :=
  add_nonneg (fejerRay_nonneg _ _) (fejerRay_nonneg _ _)

lemma fejerCap_mass (rp : 1 ≤ R) : Integrable (fejerCap R) ∧ (∫ t, fejerCap R t) = 1 := by
  unfold fejerCap
  rw [integrable_indicator_iff measurableSet_Icc,integral_indicator measurableSet_Icc]
  exact ⟨(fejerCore_cont R).integrableOn_Icc,fejerCore_mass rp⟩

lemma fejerRay_mass (rp : 1 ≤ R) : Integrable (fejerRay R) ∧ (∫ t, fejerRay R t) = 1/√(R:ℝ) := by
  have p : 0 < (R:ℝ) := Nat.cast_pos.mpr rp
  have c : 0 < 1/√(R:ℝ) := by positivity
  have h : -(2:ℝ) < -1 := by norm_num
  unfold fejerRay
  rw [integrable_indicator_iff measurableSet_Ioi,integral_indicator measurableSet_Ioi]
  refine ⟨(integrableOn_Ioi_rpow_of_lt h c).div_const _,?_⟩
  rw [integral_div,integral_Ioi_rpow_of_lt h c,show -(2:ℝ)+1 = -1 by norm_num,rpow_neg_one]
  field_simp
  nlinarith [sq_sqrt p.le]

lemma fejerEnv_mass (rp : 1 ≤ R) : Integrable (fejerEnv R) ∧ (∫ t, fejerEnv R t) = 2/√(R:ℝ) := by
  obtain ⟨i,b⟩ := fejerRay_mass rp
  have n : Integrable (fun t => fejerRay R (-t)) := by
    simpa only [zero_sub] using i.comp_sub_left 0
  refine ⟨i.add n,?_⟩
  unfold fejerEnv
  rw [integral_add i n,integral_neg_eq_self,b]
  ring

lemma fejerCap_tail (R : ℕ) (p : 1/√(R:ℝ) < |x|) :
    fejerCap R x ≤ fejerEnv R x := by
  unfold fejerCap
  by_cases hx : x ∈ Set.Icc (-(1/2:ℝ)) (1/2)
  · rw [Set.indicator_of_mem hx]
    have g : 0 < |x| := lt_of_le_of_lt (by positivity) p
    have d : fejerRay R |x| = |x|^(-(2:ℝ))/R := Set.indicator_of_mem (Set.mem_Ioi.mpr p) _
    refine (fejerCore_decay R g (_root_.abs_le.mpr hx)).trans ?_
    have m : (1/(2*|x|))^2/R ≤ fejerRay R |x| := by
      rw [d,rpow_neg g.le,rpow_two,div_pow,one_pow,← one_div]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one
        (by positivity) (pow_le_pow_left₀ g.le (by linarith) _)) (by positivity)
    refine m.trans ?_
    unfold fejerEnv
    rcases le_total 0 x with hp|hp
    · rw [abs_of_nonneg hp]
      exact le_add_of_nonneg_right (fejerRay_nonneg ..)
    · rw [abs_of_nonpos hp]
      exact le_add_of_nonneg_left (fejerRay_nonneg ..)
  · rw [Set.indicator_of_notMem hx]
    exact fejerEnv_nonneg ..

/-! ### FejerMeasure -/

def fejerMove (L x : ℝ) (f : ℝ → ℝ) (y : ℝ) := f ((x-y)/L)/L

lemma fejerMove_mass (lp : 0 < L) {f : ℝ → ℝ} (i : Integrable f) (x : ℝ) :
    Integrable (fejerMove L x f) ∧ (∫ y, fejerMove L x f y) = ∫ y, f y := by
  have a : Integrable (fun y => f (y/L)) := (integrable_comp_div_iff f lp.ne').mpr i
  refine ⟨(a.comp_sub_left x).div_const _,?_⟩
  unfold fejerMove
  rw [integral_div,integral_sub_left_eq_self (fun y => f (y/L)) volume x]
  simp only [div_eq_mul_inv]
  rw [Measure.integral_comp_mul_right,inv_inv,abs_of_pos lp,smul_eq_mul]
  field_simp

lemma fejerMove_nonneg (lp : 0 < L) {f : ℝ → ℝ} (p : ∀ t, 0 ≤ f t) (x y : ℝ) :
    0 ≤ fejerMove L x f y := div_nonneg (p _) lp.le

def fejerValue (L : ℝ) (R : ℕ) (a b x : ℝ) :=
  ∫ y in Set.Icc a b, fejerMove L x (fejerCap R) y

lemma fejerValue_unit (lp : 0 < L) (rp : 1 ≤ R) (a b x : ℝ) :
    0 ≤ fejerValue L R a b x ∧ fejerValue L R a b x ≤ 1 := by
  have p := fejerMove_nonneg lp (fejerCap_nonneg R) x
  obtain ⟨i,t⟩ := fejerMove_mass lp (fejerCap_mass rp).1 x
  exact ⟨integral_nonneg p,(setIntegral_le_integral i (Eventually.of_forall p)).trans_eq
    (t.trans (fejerCap_mass rp).2)⟩

lemma fejerMove_tail (lp : 0 < L) (R : ℕ) (h : L/√(R:ℝ) < |x-y|) :
    fejerMove L x (fejerCap R) y ≤ fejerMove L x (fejerEnv R) y := by
  refine div_le_div_of_nonneg_right (fejerCap_tail R ?_) lp.le
  rw [abs_div,abs_of_pos lp,lt_div_iff₀ lp,one_div,inv_mul_eq_div]
  exact h

lemma fejer_window_range (ord : I.OrdConnected) (sub : I ⊆ Set.Ioo 0 (N:ℝ)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ N ∧ Set.Ioo a b ⊆ I ∧ I ⊆ Set.Icc a b := by
  rcases I.eq_empty_or_nonempty with rfl|p
  · exact ⟨0,0,le_rfl,le_rfl,Nat.cast_nonneg _,by simp,Set.empty_subset _⟩
  have l : (0:ℝ) ∈ lowerBounds I := fun _ hi => (sub hi).1.le
  have u : (N:ℝ) ∈ upperBounds I := fun _ hi => (sub hi).2.le
  have lb : BddBelow I := ⟨_,l⟩
  have ub : BddAbove I := ⟨_,u⟩
  refine ⟨sInf I,sSup I,le_csInf p l,csInf_le_csSup p lb ub,csSup_le p u,?_,
    fun _ hi => ⟨csInf_le lb hi,le_csSup ub hi⟩⟩
  intro t ht
  obtain ⟨a,m,h⟩ := exists_lt_of_csInf_lt p ht.1
  obtain ⟨b,n,k⟩ := exists_lt_of_lt_csSup p ht.2
  exact ord.out m n ⟨h.le,k.le⟩

/-! ### FejerLocal -/

lemma fejer_local {H : ℝ} (l : Set.Ioo a b ⊆ I) (u : I ⊆ Set.Icc a b)
    (ax : H < |x-a|) (bx : H < |x-b|) (h : |x-y| ≤ H) :
    y ∈ Set.Icc a b ↔ x ∈ I := by
  obtain ⟨m,n⟩ := _root_.abs_le.mp h
  constructor
  · intro hy
    apply l
    constructor
    · by_contra! e
      rw [abs_of_nonpos (by linarith : x-a ≤ 0)] at ax
      linarith [hy.1]
    · by_contra! e
      rw [abs_of_nonneg (by linarith : 0 ≤ x-b)] at bx
      linarith [hy.2]
  · intro hx
    obtain ⟨a₁,b₁⟩ := u hx
    rw [abs_of_nonneg (by linarith : 0 ≤ x-a)] at ax
    rw [abs_of_nonpos (by linarith : x-b ≤ 0)] at bx
    exact ⟨by linarith,by linarith⟩

lemma fejerValue_far (lp : 0 < L) (rp : 1 ≤ R) (l : Set.Ioo a b ⊆ I) (u : I ⊆ Set.Icc a b)
    (ax : L/√(R:ℝ) < |x-a|) (bx : L/√(R:ℝ) < |x-b|) :
    |fejerValue L R a b x - I.indicator (fun _ => (1:ℝ)) x| ≤ 2/√(R:ℝ) := by
  let f := fejerMove L x (fejerCap R)
  let g := (Set.Icc a b).indicator f
  let v : ℝ → ℝ := if x ∈ I then f else fun _ => 0
  have fp : ∀ y, 0 ≤ f y := fejerMove_nonneg lp (fejerCap_nonneg R) x
  obtain ⟨fi,eq⟩ := fejerMove_mass lp (fejerCap_mass rp).1 x
  have gi : Integrable g := fi.indicator measurableSet_Icc
  have vi : Integrable v := by unfold v; split; exact fi; exact integrable_zero _ _ _
  have ve : (∫ y, v y) = I.indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x ∈ I
    · rw [Set.indicator_of_mem h]
      simp only [v,ite_eq_left h]
      exact eq.trans (fejerCap_mass rp).2
    · simp [v,h]
  have ge : fejerValue L R a b x = ∫ y, g y := (integral_indicator measurableSet_Icc).symm
  have p (y : ℝ) : ‖g y - v y‖ ≤ fejerMove L x (fejerEnv R) y := by
    by_cases e : |x-y| ≤ L/√(R:ℝ)
    · have he : g y = v y := by
        simp only [g,v,Set.indicator,fejer_local l u ax bx e]
        split <;> rfl
      rw [he,sub_self,norm_zero]
      exact fejerMove_nonneg lp (fejerEnv_nonneg _) _ _
    · refine le_trans (show ‖g y-v y‖ ≤ f y from ?_) (fejerMove_tail lp R (lt_of_not_ge e))
      simp only [g,v,Set.indicator]
      split_ifs <;> simp [Real.norm_of_nonneg (fp y),fp y]
  obtain ⟨i,h⟩ := fejerMove_mass lp (fejerEnv_mass rp).1 x
  rw [ge,← ve,← integral_sub gi vi,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le i (Eventually.of_forall p)).trans_eq (h.trans (fejerEnv_mass rp).2)

/-! ### FejerCoeff -/

def fejerCoeff (X : ℝ) (R : ℕ) (a b : ℝ) (j : ℤ) : ℂ :=
  ((fejerTint R j:ℂ) * (∫ y in Set.Icc a b, e (-(j:ℝ)/(4*X)*y))) / ((4*X:ℝ):ℂ)

lemma fejer_interval_wave {β : ℝ} (ab : a ≤ b) (nz : β ≠ 0) :
    ‖∫ y in Set.Icc a b, e (β*y)‖ ≤ 1 / |β| := by
  have t := intervalIntegral.integral_comp_add_right (fun y : ℝ => e (β*y))
    (a:=0) (b:=b-a) a
  rw [zero_add,sub_add_cancel] at t
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ab,← t]
  simp only [mul_add,e_add]
  rw [intervalIntegral.integral_mul_const,norm_mul,norm_e,mul_one]
  have h := mainArcWave_bound ((b-a)/2) nz
  rwa [mainArcWave,show 2*((b-a)/2) = b-a by ring] at h

theorem fejerCoeff_bound (xp : 0 < X) (ap : 0 ≤ a) (ab : a ≤ b) (bu : b ≤ 2*X)
    (R : ℕ) (j : ℤ) : ‖fejerCoeff X R a b j‖ ≤ 2/(1+|(j:ℝ)|) := by
  have lp : 0 < 4*X := by positivity
  have m : ‖(fejerTint R j:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (fejerTint_bound R j).1]
    exact (fejerTint_bound R j).2
  have r : ‖((4*X:ℝ):ℂ)‖ = 4*X := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos lp]
  rw [fejerCoeff,norm_div,norm_mul,r]
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) m) lp.le).trans ?_
  by_cases e₀ : j = 0
  · subst j
    simp [e,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ab)]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab)]
    field_simp
    linarith
  have p : 1 ≤ |(j:ℝ)| := by exact_mod_cast (show 1 ≤ |j| from abs_pos.mpr e₀)
  have n : (j:ℝ) ≠ 0 := by exact_mod_cast e₀
  have v := fejer_interval_wave ab (div_ne_zero (neg_ne_zero.mpr n) lp.ne')
  refine (div_le_div_of_nonneg_right v lp.le).trans ?_
  rw [abs_div,abs_neg,abs_of_pos lp]
  field_simp
  linarith

/-! ### FejerSynthesis -/

lemma fejerMove_expand (xp : 0 < X) (R : ℕ) (hx : x ∈ Set.Icc (0:ℝ) (2*X))
    (hy : y ∈ Set.Icc (0:ℝ) (2*X)) :
    (fejerMove (4*X) x (fejerCap R) y : ℂ) =
      ∑ j ∈ FejerFreq R,
        ((fejerTint R j:ℂ) * e (-(j:ℝ)/(4*X)*y)) / ((4*X:ℝ):ℂ) *
          e ((j:ℝ)/(4*X)*x) := by
  have lp : 0 < 4*X := by positivity
  have h : (x-y)/(4*X) ∈ Set.Icc (-(1/2:ℝ)) (1/2) :=
    ⟨(le_div_iff₀ lp).mpr (by linarith [hx.1,hy.2]),(div_le_iff₀ lp).mpr (by linarith [hx.2,hy.1])⟩
  rw [fejerMove,fejerCap,Set.indicator_of_mem h,Complex.ofReal_div,fejerCore_expand,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [show (j:ℝ)*((x-y)/(4*X)) = -(j:ℝ)/(4*X)*y + j/(4*X)*x by ring,e_add]
  ring

theorem fejer_synthesis (xp : 0 < X) (R : ℕ) (ap : 0 ≤ a) (bu : b ≤ 2*X)
    (hx : x ∈ Set.Icc (0:ℝ) (2*X)) :
    FejerPoly X R (fejerCoeff X R a b) x = (fejerValue (4*X) R a b x:ℂ) := by
  let g := fun (j : ℤ) (y : ℝ) =>
    ((fejerTint R j:ℂ) * e (-(j:ℝ)/(4*X)*y)) / ((4*X:ℝ):ℂ) *
      e ((j:ℝ)/(4*X)*x)
  have i (j : ℤ) (_ : j ∈ FejerFreq R) : IntegrableOn (g j) (Set.Icc a b) :=
    (show Continuous (g j) by unfold g e; fun_prop).integrableOn_Icc
  rw [fejerValue,← integral_complex_ofReal]
  symm
  have eq : Set.EqOn (fun y => (fejerMove (4*X) x (fejerCap R) y:ℂ))
      (fun y => ∑ j ∈ FejerFreq R, g j y) (Set.Icc a b) :=
    fun _ hy => fejerMove_expand xp R hx ⟨ap.trans hy.1,hy.2.trans bu⟩
  rw [setIntegral_congr_fun measurableSet_Icc eq,integral_finsetSum _ i,FejerPoly]
  exact sum_congr rfl fun j _ => by
    unfold g fejerCoeff
    rw [integral_mul_const,integral_div,integral_const_mul]

/-! ### FejerPoint -/

def fejerNear (H a : ℝ) := (Set.Icc (a-H) (a+H)).indicator (fun _ => (1:ℝ))

lemma fejerNear_nonneg (H a x : ℝ) : 0 ≤ fejerNear H a x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma fejerNear_one {H : ℝ} (h : |x-a| ≤ H) : fejerNear H a x = 1 := by
  obtain ⟨m,n⟩ := _root_.abs_le.mp h
  exact Set.indicator_of_mem (s:=Set.Icc (a-H) (a+H)) (a:=x) ⟨by linarith,by linarith⟩ _

theorem fejer_point (xp : 0 < X) (rp : 1 ≤ R)
    (ap : 0 ≤ a) (bu : b ≤ 2*X) (l : Set.Ioo a b ⊆ I) (u : I ⊆ Set.Icc a b)
    (hx : x ∈ Set.Icc (0:ℝ) (2*X)) :
    ‖FejerPoly X R (fejerCoeff X R a b) x - I.indicator (fun _ => (1:ℂ)) x‖ ≤
    fejerNear (4*X/√(R:ℝ)) a x + fejerNear (4*X/√(R:ℝ)) b x + 2/√(R:ℝ) := by
  have e : I.indicator (fun _ => (1:ℂ)) x = ((I.indicator (fun _ => (1:ℝ)) x:ℝ):ℂ) := by
    by_cases m : x ∈ I <;> simp [m]
  rw [fejer_synthesis xp R ap bu hx,e,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have lp : 0 < 4*X := by positivity
  have v : |fejerValue (4*X) R a b x - I.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
    obtain ⟨p,b⟩ := fejerValue_unit lp rp a b x
    by_cases m : x ∈ I
    · rw [Set.indicator_of_mem m]
      exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [Set.indicator_of_notMem m,sub_zero,abs_of_nonneg p]
      exact b
  rcases le_or_gt |x-a| (4*X/√(R:ℝ)) with ha|ha
  · rw [fejerNear_one ha]
    exact v.trans ((le_add_of_nonneg_right (fejerNear_nonneg ..)).trans (le_add_of_nonneg_right
      (by positivity)))
  rcases le_or_gt |x-b| (4*X/√(R:ℝ)) with hb|hb
  · rw [fejerNear_one hb]
    exact v.trans ((le_add_of_nonneg_left (fejerNear_nonneg ..)).trans (le_add_of_nonneg_right
      (by positivity)))
  exact (fejerValue_far lp rp l u ha hb).trans (le_add_of_nonneg_left
    (add_nonneg (fejerNear_nonneg ..) (fejerNear_nonneg ..)))

/-! ### FejerCount -/

lemma fejer_interval_count {r : ℕ} (qp : 0 < q) (ab : a ≤ b)
    (S : Finset ℕ) (m : ∀ n ∈ S, n ≡ r [MOD q])
    (h : ∀ n ∈ S, (n:ℝ) ∈ Set.Icc a b) :
    (S.card:ℝ) ≤ (b-a)/q+1 := by
  have p : 0 < (q:ℝ) := by exact_mod_cast qp
  rcases S.eq_empty_or_nonempty with e|ne
  · rw [e,card_empty,Nat.cast_zero]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr ab) p.le) zero_le_one
  let k := S.min' ne
  let j := S.max' ne
  have kl : k ∈ S := S.min'_mem _
  have ju : j ∈ S := S.max'_mem _
  have d (n : ℕ) (hn : n ∈ S) : r%q + q*(n/q) = n :=
    (congrArg (· + q*(n/q)) (m n hn).symm).trans (Nat.mod_add_div n q)
  have s : S.card ≤ (Icc (k/q) (j/q)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n/q)
    · intro n hn
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (S.min'_le n hn),
        Nat.div_le_div_right (S.le_max' n hn)⟩
    · intro n hn t ht eq
      change n/q = t/q at eq
      have v := d n hn
      rw [eq,d t ht] at v
      exact v.symm
  have up : k/q ≤ j/q := Nat.div_le_div_right (S.min'_le j ju)
  have e : ((Icc (k/q) (j/q)).card:ℝ) = ((j/q:ℕ):ℝ)+1-((k/q:ℕ):ℝ) := by
    rw [Nat.card_Icc,Nat.cast_sub (by omega)]
    push_cast
    ring
  have g (n : ℕ) (hn : n ∈ S) :
      ((r%q:ℕ):ℝ) + q*((n/q:ℕ):ℝ) = n := by exact_mod_cast d n hn
  refine (Nat.cast_le.mpr s : (S.card:ℝ) ≤ _).trans ?_
  rw [e,← sub_le_iff_le_add,le_div_iff₀ p]
  linarith [g j ju,g k kl,(h j ju).2,(h k kl).1]

/-! ### FejerDiscrete -/

lemma fejer_near_sum {r : ℕ} {H : ℝ} (qp : 0 < q) (hp : 0 ≤ H)
    (S : Finset ℕ) (m : ∀ n ∈ S, n ≡ r [MOD q]) (a : ℝ) :
    (∑ n ∈ S, fejerNear H a n) ≤ (2*H)/q+1 := by
  let W := S.filter fun n : ℕ => (n:ℝ) ∈ Set.Icc (a-H) (a+H)
  have b := fejer_interval_count (r:=r) (a:=a-H) (b:=a+H) qp (by linarith) W
    (fun n hn => m n (mem_filter.mp hn).1) (fun _ hn => (mem_filter.mp hn).2)
  rw [show a+H-(a-H) = 2*H by ring] at b
  refine le_trans (le_of_eq ?_) b
  unfold fejerNear W
  simp only [Set.indicator]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem fejer_discrete (xp : 0 < X) (rp : 1 ≤ R) (nx : (N:ℝ) ≤ 2*X)
    (ap : 0 ≤ a) (bu : b ≤ 2*X) (l : Set.Ioo a b ⊆ I) (u : I ⊆ Set.Icc a b)
    (q r : ℕ) (qp : 0 < q) :
    (∑ n ∈ Icc 1 N with n ≡ r [MOD q],
      ‖FejerPoly X R (fejerCoeff X R a b) n - I.indicator (fun _ => (1:ℂ)) (n:ℝ)‖) ≤
      100*(X / q / √(R:ℝ) + 1) := by
  let S := (Icc 1 N).filter fun n => n ≡ r [MOD q]
  let H := 4*X/√(R:ℝ)
  have h : 0 ≤ H := by unfold H; positivity
  have t (n : ℕ) (hn : n ∈ S) : (n:ℝ) ∈ Set.Icc 0 (2*X) :=
    ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2).trans nx⟩
  have m (n : ℕ) (hn : n ∈ S) : n ≡ r [MOD q] := (mem_filter.mp hn).2
  have k := fejer_interval_count qp (by linarith) S m t
  rw [sub_zero] at k
  refine (sum_le_sum (s:=S) fun n hn => fejer_point xp rp ap bu l u (t n hn)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  refine (add_le_add (add_le_add (fejer_near_sum qp h S m a) (fejer_near_sum qp h S m b))
    (mul_le_mul_of_nonneg_right k (by positivity))).trans ?_
  have sr : 1 ≤ √(R:ℝ) := one_le_sqrt.mpr (by exact_mod_cast rp)
  have p : 2/√(R:ℝ) ≤ 2 := div_le_self (by norm_num) sr
  unfold H
  have t₁ : 0 ≤ X / q / √(R:ℝ) := by positivity
  rw [show 2*(4*X/√(R:ℝ))/q = 8*(X/q/√(R:ℝ)) by ring,
      show (2*X/q+1)*(2/√(R:ℝ)) = 4*(X/q/√(R:ℝ)) + 2/√(R:ℝ) by ring]
  linarith only [p,t₁]

/-! ### FejerIntegral -/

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

/-! ### FejerWindow -/

/-- A single family of coefficients for each real interval, simultaneously valid on
    every residue class and on the continuous full-length prediction. The common
    majorant for the coefficients is independent of the interval and of N. -/
theorem fejer_window (xp : 0 < X) (rp : 1 ≤ R) (nx : (N:ℝ) ≤ 2*X)
    (ord : I.OrdConnected) (sub : I ⊆ Set.Ioo 0 (N:ℝ)) :
    ∃ c : ℤ → ℂ, (∀ j ∈ FejerFreq R, ‖c j‖ ≤ 2/(1+|(j:ℝ)|)) ∧
      (∀ q a : ℕ, 0 < q →
        (∑ n ∈ Icc 1 N with n ≡ a [MOD q], ‖FejerPoly X R c n - I.indicator
          (fun _ => (1:ℂ)) (n:ℝ)‖) ≤ 100*(X / q / √(R:ℝ) + 1)) ∧
      ‖(∫ y in (0:ℝ)..N, FejerPoly X R c y) - (volume.real I : ℂ)‖ ≤ 100*X/√(R:ℝ) := by
  obtain ⟨a,b,p,h,k,l,u⟩ := fejer_window_range ord sub
  have bu := k.trans nx
  exact ⟨fejerCoeff X R a b, fun j _ => fejerCoeff_bound xp p h bu R j,
    fejer_discrete xp rp nx p bu l u,fejer_integral xp rp nx ord sub p bu l u⟩

end

end GoldbachReview
end
