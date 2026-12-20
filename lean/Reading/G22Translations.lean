import G17Bands
import G19Fractions

/-! # 22　两个平移方向

统一左右平移的变量替换与对偶向量，合并网格代价。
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
open MeasureTheory
open Filter

section
variable {X W η D r : ℝ} {j : ℤ}

/-! ### ShiftDecay -/

def coordinateCost (D η : ℝ) := 2*(D/η^3)^2

set_option maxRecDepth 3000 in
theorem coordinate_decay :
    ∃ D : ℝ, 0 < D ∧ ∀ {X W η r : ℝ} {j : ℤ},
      0 < X → 0 < W → η*X ≤ 1024*W → W ≤ 3072*X → 0 < η → η ≤ 1 →
      ‖arcKernel (primeCutoff_smooth η) X W j r‖^2 ≤ coordinateCost D η / (1+|r|) := by
  obtain ⟨A,ap,a⟩ := prime_kernel_band
  obtain ⟨C,cp,c⟩ := prime_arc_two
  let D := A+arcLowCost C
  have l : 0 < arcLowCost C := by unfold arcLowCost; positivity
  have dp : 0 < D := by unfold D; positivity
  refine ⟨D,dp,?_⟩
  intro X W η r j xp wp lo up hp hu
  have u : 0 < D/η^3 := by positivity
  rw [le_div_iff₀ (by positivity)]
  rcases le_total |r| 1 with small | large
  · obtain ⟨p⟩ := c X W η xp wp up hp hu
    have m := arcKernel_low (j:=j) (t:=r) (primeCutoff_smooth _) p xp wp.le up
      (_root_.abs_le.mp (small.trans (by norm_num)))
    have k : 1 ≤ heightWeight j := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    have b : arcLowCost (C/η^2) = arcLowCost C / η^2 := by unfold arcLowCost; ring
    rw [b] at m
    have z := (m.trans (div_le_self (by positivity) k)).trans
      (show arcLowCost C / η^2 ≤ D/η^3 by
        exact (div_le_div_of_nonneg_right (by unfold D; linarith : arcLowCost C ≤ D)
          (by positivity : 0 ≤ η^2)).trans
          (div_le_div_of_nonneg_left dp.le (by positivity)
            (pow_le_pow_of_le_one hp.le hu (by decide))))
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) z 2)
      (by linarith : 1+|r| ≤ 2) (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  · have rp := zero_lt_one.trans_le large
    have m := a (j:=j) xp wp lo up hp hu rp le_rfl
    have z := m.trans (show A/η^3/√|r| ≤ D/η^3/√|r| from
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by unfold D; linarith)
        (by positivity)) (by positivity))
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) z 2)
      (by linarith : 1+|r| ≤ 2*|r|) (by positivity) (by positivity)).trans_eq ?_
    rw [div_pow,sq_sqrt rp.le]
    unfold coordinateCost
    field_simp

end

section

/-! ### ShiftDual -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Finset SourcePoint} {u : SourcePoint → E} {C U M : ℝ}

lemma shift_adjoint (p : 0 ≤ U) (bound : ∀ b : SourcePoint → ℂ, ‖∑ z ∈ S, b z • u z‖^2 ≤
    U * ∑ z ∈ S, ‖b z‖^2) {g : E →L[ℂ] ℂ} (hg : ‖g‖ ≤ 1) :
    ∑ z ∈ S, ‖g (u z)‖^2 ≤ U := by
  let a := ∑ z ∈ S, ‖g (u z)‖^2
  have h := bound fun z => conj (g (u z))
  simp only [Complex.norm_conj] at h
  let w := ∑ z ∈ S, conj (g (u z)) • u z
  have e : g w = (a:ℂ) := by
    simp only [w,a,map_sum,map_smul,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_pow]
    exact sum_congr rfl fun z _ => by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have r := pow_le_pow_left₀ (norm_nonneg (g w))
    ((g.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hg)) 2
  rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs] at r
  have b : a^2 ≤ U*a := r.trans h
  change a ≤ U
  rcases le_or_gt a 0 with l|l
  · exact l.trans p
  exact le_of_mul_le_mul_right (by rwa [← sq]) l

theorem shift_dual {b : SourcePoint → ℂ}
    (moment : (∑ z ∈ S, ‖b z‖^(31/16:ℝ)) ≤ C)
    (up : 0 ≤ U) (mp : 0 ≤ M)
    (bound : ∀ a : SourcePoint → ℂ, ‖∑ z ∈ S, a z • u z‖^2 ≤ U * ∑ z ∈ S, ‖a z‖^2)
    (column : ∀ z ∈ S, ‖u z‖^2 ≤ M) :
    ‖∑ z ∈ S, b z • u z‖^2 ≤ C^(32/31:ℝ) * U^(30/31:ℝ) * M^(1/31:ℝ) := by
  obtain ⟨g,hg,eq⟩ := exists_dual_vector'' ℂ (∑ z ∈ S, b z • u z)
  have c (z) (hz : z ∈ S) : ‖g (u z)‖^2 ≤ M :=
    (pow_le_pow_left₀ (norm_nonneg _) ((g.le_opNorm (u z)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hg)) 2).trans (column z hz)
  have t := dual_test moment (shift_adjoint up bound hg) c mp
  simp only [map_sum,map_smul,smul_eq_mul] at eq
  rwa [eq,RCLike.norm_ofReal,sq_abs] at t

end

section
variable {X θ T t s x : ℝ} {p : ℕ × ℕ} {U : ℝ → ℝ}

/-! ### ShiftWeight -/

def shifts (X θ : ℝ) : Finset (ℕ × ℕ) :=
  ((moduli X θ) ×ˢ range ⌊X^θ⌋₊).filter fun p => p.2 < p.1 ∧ p.2.Coprime p.1

lemma shifts_mem : p ∈ shifts X θ ↔ p.1 ∈ moduli X θ ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  simp only [shifts,mem_filter,mem_product,mem_range]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1.trans_le (mem_Icc.mp h.1).2⟩,h.2⟩⟩

lemma shifts_sum (X θ : ℝ) (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ shifts X θ, f p = ∑ d ∈ moduli X θ, ∑ a ∈ range d with a.Coprime d, f (d,a) := by
  rw [shifts,sum_filter,sum_product]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨h.1.trans_le (mem_Icc.mp hd).2,h⟩⟩

def turn (t s : ℝ) (p : ℕ × ℕ) := s * ((p.2:ℝ)/p.1 + t)

def shiftGate (X T t s : ℝ) (p : ℕ × ℕ) :=
  {x : ℝ | (if s = 1 then x else x + turn t s p) ∈ minorSet X T p.1}

def shiftTerm (X T t s : ℝ) (p : ℕ × ℕ) (x : ℝ) :=
  if x ∈ shiftGate X T t s p then (tau p.1)⁻¹ * primeSquare X (x + turn t s p) else 0

def shiftWeight (X θ T t s x : ℝ) := X * ∑ p ∈ shifts X θ, shiftTerm X T t s p x

lemma shiftGate_meas (X T t s : ℝ) (p : ℕ × ℕ) :
    MeasurableSet (shiftGate X T t s p) :=
  (minor_measurable p.1 T (T/X)).preimage
    (show Measurable (fun x : ℝ => if s = 1 then x else x + turn t s p) by
      by_cases h : s = 1 <;> simp only [h,↓reduceIte] <;> fun_prop)

lemma primeSquare_cont (X : ℝ) : Continuous (primeSquare X) := by
  unfold primeSquare
  simp_rw [primeWave_eq]
  unfold e
  fun_prop

lemma primeSquare_period (X : ℝ) : Function.Periodic (primeSquare X) 1 := by
  intro x
  unfold primeSquare
  rw [show primeWave X (x+1) = primeWave X x by simpa using primeWave_shift X x 1]

lemma shiftTerm_meas (X T t s : ℝ) (p : ℕ × ℕ) :
    Measurable (shiftTerm X T t s p) :=
  Measurable.ite (shiftGate_meas X T t s p)
    (measurable_const.mul ((primeSquare_cont X).measurable.comp
      (measurable_id.add_const _))) measurable_const

lemma shiftWeight_meas (X θ T t s : ℝ) : Measurable (shiftWeight X θ T t s) :=
  measurable_const.mul (measurable_fun_sum _ fun p _ => shiftTerm_meas X T t s p)

lemma shiftTerm_nn (X T t s : ℝ) (p : ℕ × ℕ) (x : ℝ) : 0 ≤ shiftTerm X T t s p x := by
  unfold shiftTerm primeSquare tau
  split <;> positivity

lemma shiftWeight_nn (xp : 0 ≤ X) (θ T t s x : ℝ) : 0 ≤ shiftWeight X θ T t s x :=
  mul_nonneg xp (sum_nonneg fun _ _ => shiftTerm_nn ..)

/-! ### ShiftCap -/

lemma primeSquare_neg (X x : ℝ) : primeSquare X (-x) = primeSquare X x := by
  have h : primeWave X (-x) = conj (primeWave X x) := by
    rw [primeWave_eq,primeWave_eq,map_div₀,map_sum]
    simp only [map_mul,Complex.conj_ofReal,← Complex.star_def,← e_neg,mul_neg]
  simp [primeSquare,h]

def shiftCap (X : ℝ) := 6*X*log (2*X)^2

lemma shiftTurn_square (X x t : ℝ) (h : s = 1 ∨ s = -1) (p : ℕ × ℕ) :
    primeSquare X (x + turn t s p) =
      primeSquare X (s*x+t+(p.2:ℝ)/p.1) := by
  unfold turn
  rcases h with rfl|rfl
  · congr 1; ring
  · rw [← primeSquare_neg X (x+_)]
    congr 1
    ring

lemma shiftTerm_cap (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (t T x : ℝ) :
    X * (∑ p ∈ shifts X θ, shiftTerm X T t s p x) ≤ shiftCap X := by
  have h : 0 < X := by linarith
  have mx : (⌊X^θ⌋₊:ℝ) ≤ √X := by
    rw [sqrt_eq_rpow]
    exact (Nat.floor_le (by positivity)).trans (rpow_le_rpow_of_exponent_le xp th)
  have sq := (pow_le_pow_left₀ (by positivity) mx 2).trans_eq (sq_sqrt h.le)
  have g : (∑ p ∈ shifts X θ, shiftTerm X T t s p x) ≤ fareyMass ⌊X^θ⌋₊ (primeWave X) (s*x+t) := by
    rw [shifts_sum]
    refine sum_le_sum fun d hd => sum_le_sum fun a ha => ?_
    change _ ≤ primeSquare X (s*x+t+(a:ℝ)/d)
    rw [← shiftTurn_square X x t ss (d,a)]
    unfold shiftTerm primeSquare
    split
    · exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀
        (tau_ge_one_major (mem_Icc.mp hd).1))
    · exact sq_nonneg _
  refine (mul_le_mul_of_nonneg_left (g.trans (translation_mass xp _ _)) h.le).trans ?_
  calc
    _ ≤ X * ((2*X+X) * (2*log (2*X)^2/X)) := by gcongr
    _ = shiftCap X := by unfold shiftCap; field_simp; ring

lemma shiftWeight_bound (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1) (t T x : ℝ) :
    shiftWeight X θ T t s x ≤ shiftCap X := shiftTerm_cap xp th ss t T x

/-! ### ShiftPeriod -/

abbrev shiftDomain := Set.Ioc (0:ℝ) 1

lemma shift_integral (h : Function.Periodic U 1) (a : ℝ) :
    (∫ x in shiftDomain, U (x+a)) = ∫ x in shiftDomain, U x := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right,zero_add,add_comm 1 a,
    integral_add_one_eq_of_periodic _ h, intervalIntegral.integral_of_le zero_le_one]

lemma minor_period (X T x : ℝ) {d : ℕ} (hd : 0 < d) :
    x+1 ∈ minorSet X T d ↔ x ∈ minorSet X T d := by
  have m := minor_add_iff (x:=x) (T:=T) (r:=T/X) hd (d:ℤ)
  rwa [Int.cast_natCast,div_self (by positivity : (d:ℝ) ≠ 0)] at m

lemma shift_left (X T t : ℝ) (p : ℕ × ℕ) (U : ℝ → ℝ) :
    (∫ x in shiftDomain, shiftTerm X T t 1 p x * U x) =
      (tau p.1)⁻¹ * ∫ x in shiftDomain ∩ minorSet X T p.1,
        U x * primeSquare X (x + (p.2:ℝ)/p.1 + t) := by
  rw [← setIntegral_indicator (show MeasurableSet (minorSet X T p.1) from minor_measurable ..),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  by_cases h : x ∈ minorSet X T p.1 <;>
    simp [shiftTerm,shiftGate,Set.indicator,h,turn,add_assoc]; ring

lemma shift_right (X T t : ℝ) (dp : 0 < p.1) (per : Function.Periodic U 1) :
    (∫ x in shiftDomain, shiftTerm X T t (-1) p x * U x) =
      (tau p.1)⁻¹ * ∫ x in shiftDomain ∩ minorSet X T p.1,
        primeSquare X x * U (x + (p.2:ℝ)/p.1 + t) := by
  let y := (p.2:ℝ)/p.1 + t
  let f := (minorSet X T p.1).indicator (fun x => primeSquare X x * U (x+y))
  have hf : Function.Periodic f 1 := by
    intro x
    simp only [f,Set.indicator,minor_period _ _ _ dp,primeSquare_period X x,
      show x+1+y=x+y+1 by ring,per (x+y)]
  simp_rw [add_assoc]
  rw [← setIntegral_indicator (show MeasurableSet (minorSet X T p.1) from minor_measurable ..),
    ← shift_integral hf (-y),← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  have z : turn t (-1) p = -y := by simp [turn,y]
  by_cases h : x + -y ∈ minorSet X T p.1 <;>
    norm_num [f,shiftTerm,shiftGate,Set.indicator,h,z,mul_assoc]

/-! ### ShiftForm -/

def shiftForm (X θ T t s : ℝ) (U : ℝ → ℝ) :=
  ∫ x in shiftDomain, shiftWeight X θ T t s x * U x

lemma shift_mul_int (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (hi : IntegrableOn U shiftDomain) :
    IntegrableOn (fun x => shiftWeight X θ T t s x * U x) shiftDomain :=
  Integrable.bdd_mul hi (shiftWeight_meas _ _ _ _ _).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (shiftWeight_nn (zero_le_one.trans xp) _ _ _ _ _)]
      exact shiftWeight_bound xp th ss t T x)

theorem shift_expand (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (hi : IntegrableOn U shiftDomain) :
    shiftForm X θ T t s U =
      X * ∑ p ∈ shifts X θ, ∫ x in shiftDomain, shiftTerm X T t s p x * U x := by
  have nn : 0 < X := zero_lt_one.trans_le xp
  have m (p) (hp : p ∈ shifts X θ) :
      IntegrableOn (fun x => shiftTerm X T t s p x * U x) shiftDomain := by
    apply Integrable.bdd_mul hi (shiftTerm_meas X T t s p).aestronglyMeasurable
      (c:=shiftCap X/X)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (shiftTerm_nn ..),le_div_iff₀ nn,mul_comm]
    exact (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun p => shiftTerm X T t s p x) (fun _ _ => shiftTerm_nn ..) hp)
      nn.le).trans (shiftTerm_cap xp th ss t T x)
  rw [← integral_finsetSum _ m,← integral_const_mul]
  simp only [shiftForm,shiftWeight,mul_assoc,sum_mul]

theorem shift_minor (xp : 1 ≤ X) (th : θ ≤ 1/2) (T t : ℝ)
    (per : Function.Periodic U 1) (hi : IntegrableOn U shiftDomain) :
    minorForm X θ T t U (primeSquare X) = shiftForm X θ T t 1 U ∧
    minorForm X θ T t (primeSquare X) U = shiftForm X θ T t (-1) U := by
  rw [shift_expand xp th (.inl rfl) T t hi,shift_expand xp th (.inr rfl) T t hi,
    shifts_sum,shifts_sum]
  constructor
  · simp_rw [shift_left]
    rfl
  · unfold minorForm
    congr 1
    refine sum_congr rfl fun d hd => sum_congr rfl fun a _ => ?_
    exact (shift_right X T t (p:=(d,a)) (mem_Icc.mp hd).1 per).symm

/-! ### ShiftFlip -/

lemma shift_int (h : Function.Periodic U 1) (hi : IntegrableOn U shiftDomain) (a : ℝ) :
    IntegrableOn (fun x => U (x+a)) shiftDomain := by
  have k : IntervalIntegrable U volume 0 (0+1) := by
    rw [zero_add,intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hi
  have m := (h.intervalIntegrable one_ne_zero k (0+a) (1+a)).comp_add_right a
  rw [add_sub_cancel_right,add_sub_cancel_right,
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at m
  exact m

def shiftProbe (X T t s : ℝ) (U : ℝ → ℝ) (p : ℕ × ℕ) (x : ℝ) :=
  if x + -turn t s p ∈ shiftGate X T t s p then (tau p.1)⁻¹ * U (x + -turn t s p) else 0

lemma shiftTerm_period (X T t s : ℝ) (dp : 0 < p.1) :
    Function.Periodic (shiftTerm X T t s p) 1 := by
  intro x
  have e : x+1 ∈ shiftGate X T t s p ↔ x ∈ shiftGate X T t s p := by
    by_cases h : s = 1 <;> simp only [shiftGate,Set.mem_ofPred_eq,h,↓reduceIte,
      show x+1+turn t s p=x+turn t s p+1 by ring,minor_period _ _ _ dp]
  simp only [shiftTerm,e,show x+1+turn t s p=x+turn t s p+1 by ring,primeSquare_period X (x+turn t s p)]

lemma shift_flip_term (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (per : Function.Periodic U 1) (hi : IntegrableOn U shiftDomain)
    (hp : p ∈ shifts X θ) :
    let g := fun x => primeSquare X x * shiftProbe X T t s U p x
    IntegrableOn g shiftDomain ∧ (∫ x in shiftDomain, g x) =
      ∫ x in shiftDomain, shiftTerm X T t s p x * U x := by
  let f := fun x => shiftTerm X T t s p x * U x
  have h : Function.Periodic f 1 :=
    (shiftTerm_period X T t s (p:=p) (mem_Icc.mp (shifts_mem.mp hp).1).1).mul per
  have m : IntegrableOn f shiftDomain := by
    apply Integrable.bdd_mul hi (shiftTerm_meas X T t s p).aestronglyMeasurable
      (c:=shiftCap X/X)
    have nn : 0 < X := zero_lt_one.trans_le xp
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (shiftTerm_nn ..),le_div_iff₀ nn,mul_comm]
    exact (mul_le_mul_of_nonneg_left (single_le_sum
      (f:=fun p => shiftTerm X T t s p x) (fun _ _ => shiftTerm_nn ..) hp)
      nn.le).trans (shiftTerm_cap xp th ss t T x)
  have z : (fun x => primeSquare X x * shiftProbe X T t s U p x) =
      fun x => f (x + -turn t s p) := by
    funext x
    simp only [f,shiftProbe,shiftTerm,neg_add_cancel_right]
    split <;> ring
  dsimp only
  rw [z]
  exact ⟨shift_int h m _,shift_integral h _⟩

lemma shift_probe_gate (ss : s = 1 ∨ s = -1) (u : |t| ≤ T/(2*X)) (dp : 0 < p.1)
    (m : x + -turn t s p ∈ shiftGate X T t s p) :
    x + -s*t ∈ minorAway p.1 T (T/(2*X)) := by
  rcases ss with rfl | rfl
  · have a : x + -turn t 1 p ∈ minorSet X T p.1 := by simpa [shiftGate] using m
    have b := minor_add dp a (p.2:ℤ)
    rw [Int.cast_natCast,show x + -turn t 1 p + (p.2:ℝ)/p.1 = x + -1*t by
      unfold turn; ring] at b
    simpa using minor_half (t:=0) b
      (by rw [abs_zero]; exact (abs_nonneg _).trans u)
  · have a : x ∈ minorSet X T p.1 := by
      norm_num [shiftGate] at m
      exact m
    simpa using minor_half a u

/-! ### ShiftColumn -/

lemma primeSquare_mass (xp : 1 ≤ X) :
    X * (∫ x in shiftDomain, primeSquare X x) ≤ 8*log (2*X)^2 := by
  have h := sampling5 xp 0 (Q:=0) (by simp; linarith)
  simpa [primeSquare,fareyMass,intervalIntegral.integral_of_le zero_le_one,shiftDomain]
    using h

lemma shift_column (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (per : Function.Periodic U 1) (hi : IntegrableOn U shiftDomain)
    {K : ℝ} (kp : 0 ≤ K)
    (b : ∀ x ∈ shiftDomain, ∑ p ∈ shifts X θ, shiftProbe X T t s U p x ≤ K) :
    shiftForm X θ T t s U ≤ K * (8*log (2*X)^2) := by
  have m := fun p hp => shift_flip_term (p:=p) xp th ss T t per hi hp
  have ip : IntegrableOn (primeSquare X) shiftDomain :=
    (primeSquare_cont X).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have k : IntegrableOn (fun x => ∑ p ∈ shifts X θ, primeSquare X x *
      shiftProbe X T t s U p x) shiftDomain :=
    integrable_finsetSum _ fun p hp => (m p hp).1
  rw [shift_expand xp th ss T t hi]
  have h : (∑ p ∈ shifts X θ, ∫ x in shiftDomain, shiftTerm X T t s p x * U x) ≤
      K * ∫ x in shiftDomain, primeSquare X x := by
    rw [sum_congr rfl (fun p hp => (m p hp).2.symm),
      ← integral_finsetSum _ (fun p hp => (m p hp).1),← integral_const_mul]
    refine setIntegral_mono_on k (ip.const_mul K) measurableSet_Ioc fun x hx => ?_
    rw [← mul_sum,mul_comm K]
    exact mul_le_mul_of_nonneg_left (b x hx) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h (zero_le_one.trans xp)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (primeSquare_mass xp) kp

lemma shift_upper (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (T t : ℝ) (hi : IntegrableOn U shiftDomain) (nn : ∀ x, 0 ≤ U x) :
    shiftForm X θ T t s U ≤ 6*log (2*X)^2 * (X * ∫ x in shiftDomain, U x) := by
  have h := shift_mul_int xp th ss T t hi
  rw [show 6*log (2*X)^2 * (X * ∫ x in shiftDomain, U x) =
      shiftCap X * ∫ x in shiftDomain, U x by unfold shiftCap; ring,← integral_const_mul]
  exact setIntegral_mono_on h (hi.const_mul _) measurableSet_Ioc fun x _ =>
    mul_le_mul_of_nonneg_right (shiftWeight_bound xp th ss t T x) (nn x)

end

section
variable {X θ T t s G B σ D x : ℝ}

/-! ### GridShiftAccumulate -/

def GridPaid (X θ T t s : ℝ) (U : ℝ → ℝ) (D : ℝ) : Prop :=
  IntegrableOn U shiftDomain ∧ shiftForm X θ T t s U ≤ D

lemma GridPaid.sum {ι : Type*} (xp : 1 ≤ X) (th : θ ≤ 1/2)
    (ss : s = 1 ∨ s = -1) {C : ℝ} (dp : 0 ≤ D)
    (I : Finset ι) (c : (I.card:ℝ) ≤ C) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ I, GridPaid X θ T t s (f i) D) :
    GridPaid X θ T t s (fun x => ∑ i ∈ I, f i x) (C*D) := by
  refine ⟨integrable_finsetSum _ (fun i hi => (h i hi).1),?_⟩
  have ig (i : ι) (hi : i ∈ I) :=
    shift_mul_int xp th ss T t (h i hi).1
  unfold shiftForm
  simp_rw [mul_sum]
  rw [integral_finsetSum _ ig]
  refine (sum_le_sum (fun i hi => (h i hi).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right c dp

lemma GridPaid.compare (xp : 1 ≤ X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    {U V : ℝ → ℝ} {K : ℝ} (kp : 0 ≤ K) (u : Measurable U)
    (up : ∀ x, 0 ≤ U x) (b : ∀ x ∈ shiftDomain, U x ≤ K * V x)
    (h : GridPaid X θ T t s V D) : GridPaid X θ T t s U (K * D) := by
  have iv : IntegrableOn (fun x => K * V x) shiftDomain := h.1.const_mul K
  have iu : IntegrableOn U shiftDomain := by
    refine iv.mono' u.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet shiftDomain from measurableSet_Ioc)]
      with x hx
    rw [Real.norm_of_nonneg (up x)]
    exact b x hx
  refine ⟨iu,le_trans ?_ (mul_le_mul_of_nonneg_left h.2 kp)⟩
  unfold shiftForm
  rw [← integral_const_mul]
  apply setIntegral_mono_on (shift_mul_int xp th ss T t iu)
    ((shift_mul_int xp th ss T t h.1).const_mul K) measurableSet_Ioc
  intro x hx
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (b x hx) (shiftWeight_nn (zero_le_one.trans xp) _ _ _ _ _)

def gridFoldLoss (X : ℝ) := 8*(1+log X)*foldCost X^2

lemma gridFoldLoss_log : LogBound gridFoldLoss := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  exact ((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l).mul (foldCost_log.pow 2)

/-! ### GridShiftPicked -/

lemma grid_mask (q a : ℕ) [NeZero q] (S U : Finset SourcePoint) (sub : U ⊆ S)
    (b : SourcePoint → ℂ) (K : ℤ → ℝ → ℂ) (ξ : ℝ) :
    arcWindow q a S (fun z => if z ∈ U then b z else 0) K ξ =
    arcWindow q a U b K ξ := by
  have eq : S.filter (fun z => z ∈ U) = U := by
    ext z
    exact mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
  conv_rhs => rw [← eq]
  simp only [arcWindow,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : z ∈ U <;> simp [h]

def gridPickedOp (X G B σ : ℝ) (i : ℕ) (x : ℝ) : BoxFunc :=
  fun r u => arcOperator (primeCutoff_smooth (primeWidth X G)) X
    (volumeScale (slots r) (extendIndex u)) B i (fun z =>
      if z ∈ picked (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
        X (2^i) B σ then
          sourceCoeff (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff X z
      else 0) x

def gridScales (X : ℝ) := (range (depth X+1)).filter fun i => (2:ℝ)^i ≤ X^(1/2:ℝ)

lemma grid_picked_tile (xp : 1 < X) (G B σ : ℝ) (hx : x ∈ shiftDomain) :
    ∃ i ∈ gridScales X, circleChosen X G B σ x =
      ‖arcFold X (primeWidth X G) (gridPickedOp X G B σ i x)‖ := by
  have h : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  obtain ⟨⟨q,a⟩,ha,i,hi,b⟩ := tile_cover xp.le h
  have qp : 1 ≤ q := (arcList_iff.mp ha).1.1
  let inst : NeZero q := ⟨by omega⟩
  have big : (q:ℝ)*2^i ≤ X^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    exact tile_size ha b
  refine ⟨i,mem_filter.mpr ⟨hi,(le_mul_of_one_le_left (by positivity)
    (show (1:ℝ) ≤ q by exact_mod_cast qp)).trans big⟩,?_⟩
  rw [circleChosen,circlePart_on _ xp h ha b,arcChosenSum]
  symm
  apply congrArg norm
  apply arcFold_congr
  intro r _ u _
  unfold gridPickedOp
  rw [on_tile _ xp.le _ _ _ _ h ha b,branch_eq_window _ _ _ _ _ _
    (one_le_pow₀ (by norm_num)) big]
  unfold arcPickedAt arcBoxAt
  exact grid_mask _ _ _ (picked (slots r) (extendIndex u) (ingredients (muCut X) r)
    standardCutoff_smooth X (2^i) B σ) (filter_subset _ _) _ _ _

/-! ### GridShiftAssemble -/

def gridRow (X G B σ : ℝ) (i r : ℕ) (x : ℝ) :=
  ∑ u ∈ activeSet (slots r) (depth X) X (primeWidth X G), ‖gridPickedOp X G B σ i x r u‖^2

def gridRows (X G B σ : ℝ) (i : ℕ) (x : ℝ) :=
  ∑ r ∈ range 5, gridRow X G B σ i r x

lemma grid_picked_major (xp : 1 < X) (G B σ : ℝ) (hx : x ∈ shiftDomain) :
    circleChosen X G B σ x ^ 2 ≤ foldCost X * ∑ i ∈ gridScales X, gridRows X G B σ i x := by
  obtain ⟨i,hi,e⟩ := grid_picked_tile xp G B σ hx
  rw [e]
  refine (arcFold_sq xp (primeWidth X G) (gridPickedOp X G B σ i x)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (foldCost_nonneg X)
  exact single_le_sum (f:=fun j => gridRows X G B σ j x)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hi

lemma grid_paid_rows (xp : 1 < X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (dp : 0 ≤ D) (i : ℕ)
    (h : ∀ r, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X (primeWidth X G),
      shiftForm X θ T t s (fun x => ‖gridPickedOp X G B σ i x r u‖^2) ≤ D) :
    GridPaid X θ T t s (gridRows X G B σ i) (foldCost X * D) := by
  let L := (8*(1+log X))^10
  have lp : 0 ≤ L := by unfold L; positivity
  have row (r : ℕ) (hr : r ∈ range 5) :
      GridPaid X θ T t s (gridRow X G B σ i r) (L*D) := by
    have p := mem_range.mp hr
    apply GridPaid.sum xp.le th ss dp _ (active_count_log (slots_small p) xp (primeWidth X G))
      (fun u x => ‖gridPickedOp X G B σ i x r u‖^2)
    intro u hu
    have wp : 0 < volumeScale (slots r) (extendIndex u) :=
      zero_lt_one.trans_le (volume_one _ _)
    exact ⟨operator_integrable _ xp wp _ _ _,h r p u hu⟩
  rw [foldCost,mul_assoc]
  exact GridPaid.sum xp.le th ss (mul_nonneg lp dp) (range 5)
    (by norm_num : ((range 5).card:ℝ) ≤ 1024) (gridRow X G B σ i) row

theorem grid_shift_assemble (xp : 1 < X) (th : θ ≤ 1/2) (ss : s = 1 ∨ s = -1)
    (dp : 0 ≤ D) (h : ∀ i : ℕ, (2:ℝ)^i ≤ X^(1/2:ℝ) → ∀ r, r < 5 →
      ∀ u ∈ activeSet (slots r) (depth X) X (primeWidth X G),
        shiftForm X θ T t s (fun x => ‖gridPickedOp X G B σ i x r u‖^2) ≤ D) :
    IntegrableOn (fun x => circleChosen X G B σ x ^ 2) shiftDomain ∧
    shiftForm X θ T t s (fun x => circleChosen X G B σ x ^ 2) ≤ gridFoldLoss X * D := by
  have c : ((gridScales X).card:ℝ) ≤ 8*(1+log X) := by
    refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact depth_bound xp
  have m := GridPaid.sum xp.le th ss (mul_nonneg (foldCost_nonneg X) dp) _ c
    (gridRows X G B σ) (fun i hi => grid_paid_rows xp th ss dp i (h i (mem_filter.mp hi).2))
  rw [show gridFoldLoss X * D =
      foldCost X * (8*(1+log X) * (foldCost X*D)) by unfold gridFoldLoss; ring]
  exact GridPaid.compare xp.le th ss (foldCost_nonneg X)
    ((chosen_measurable X (primeWidth X G) B σ).pow_const 2) (fun _ => sq_nonneg _)
    (fun _ hx => grid_picked_major xp G B σ hx) m

end

section
variable {X θ T t s G B σ D x : ℝ}

variable {C : ℝ}

/-! ### GridShiftOutcome -/

/-- A loss exponent independent of T suffices. All sufficiently large
    modulation exponents work, in both orders of the minor-arc form. -/
theorem grid_shift_outcome (th : θ < 1/2)
    (h : ∀ᶠ X : ℝ in atTop, ∀ T t s : ℝ, 0 < T → |t| ≤ T/(2*X) → s = 1 ∨ s = -1 →
      ∀ i : ℕ, (2:ℝ)^i ≤ X^(1/2:ℝ) → ∀ r, r < 5 →
      ∀ u ∈ activeSet (slots r) (depth X) X (primeWidth X G),
        shiftForm X θ T t s (fun x => ‖gridPickedOp X G B σ i x r u‖^2) ≤
          log X^C * gridCost X T (X^θ)^(1/31:ℝ)) :
    ∃ P₀ : ℝ, 4*G < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ᶠ X : ℝ in atTop,
      IntegrableOn (fun x => circleChosen X G B σ x ^ 2) shiftDomain ∧
      (let T := log X^P
       ∀ t s : ℝ, |t| ≤ T/(2*X) → s = 1 ∨ s = -1 →
         shiftForm X θ T t s (fun x => circleChosen X G B σ x ^ 2) ≤ log X^(-G-10)) := by
  obtain ⟨A,_,a⟩ := gridFoldLoss_log
  refine ⟨max (4*G+1) (62*(A+C+G+11)),lt_of_lt_of_le (by linarith) (le_max_left _ _),?_⟩
  intro P hp
  have b := gridCost_power (C:=A+C) (G:=G) th ((le_max_right _ _).trans hp)
  filter_upwards [h,a,b,eventually_gt_atTop 1] with X m f l xp
  let T := log X^P
  have x0 := zero_lt_one.trans xp
  have lg := log_pos xp
  have p : 0 < T := by unfold T; positivity
  have nn : 0 ≤ gridCost X T (X^θ)^(1/31:ℝ) :=
    rpow_nonneg (gridCost_nonnegative x0 _ _) _
  have dp : 0 ≤ log X^C * gridCost X T (X^θ)^(1/31:ℝ) := by positivity
  have r (t s : ℝ) (u : |t| ≤ T/(2*X)) (e : s = 1 ∨ s = -1) :=
    grid_shift_assemble xp th.le e dp (m T t s p u e)
  refine ⟨(r 0 1 (by rw [abs_zero]; positivity) (.inl rfl)).1,?_⟩
  dsimp only
  intro t s u e
  refine (r t s u e).2.trans ?_
  rw [rpow_add lg,mul_assoc] at l
  exact (mul_le_mul_of_nonneg_right f.2 dp).trans l

end

end GoldbachReview
end
