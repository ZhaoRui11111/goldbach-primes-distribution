import G24Spectrum
import G27Windows

/-! # 28　恢复素数与任意端点

剔除两侧高次素数幂，将共同频率权重带回行范数。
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
open scoped ArithmeticFunction.vonMangoldt

section
variable {X A b θ P B D : ℝ} {N q a R n : ℕ} {I : Set ℝ}

/-! ### RecoverPowers -/

/-- All higher prime powers up to N, with an intentionally redundant grid. -/
def powerGrid (N : ℕ) :=
  ((Icc 1 N.sqrt) ×ˢ (Icc 1 (Nat.log 2 N))).image (fun p => p.1 ^ p.2)

def powerExceptions (N : ℕ) :=
  powerGrid N ∪ (powerGrid N).image (fun p => N-p)

lemma power_mem (hn : n ≤ N) (np : ¬ n.Prime) (nz : Λ n ≠ 0) :
    n ∈ powerGrid N := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp nz)
  have k2 : 2 ≤ k := by
    by_contra h
    rw [show k = 1 by omega, pow_one] at np
    exact np hp
  have ps : p ≤ N.sqrt := Nat.le_sqrt.mpr (by
    rw [← sq]
    exact (pow_le_pow_right₀ hp.one_le k2).trans hn)
  have kl := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left hp.two_le k).trans hn)
  exact mem_image.mpr ⟨(p,k),mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos,ps⟩,
    mem_Icc.mpr ⟨hk,kl⟩⟩,rfl⟩

lemma power_card (hp : 0 < N) (hx : (N:ℝ) ≤ 2*X) :
    ((powerExceptions N).card:ℝ) ≤ 8 * √X * log (2*X) := by
  have pc : (powerExceptions N).card ≤ 2 * (N.sqrt * Nat.log 2 N) := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    rw [← two_mul]
    apply Nat.mul_le_mul_left
    exact card_image_le.trans (by simp)
  have xp : 0 < X := by linarith [Nat.cast_pos (α:=ℝ) |>.mpr hp]
  have h : (N.sqrt:ℝ) ≤ 2 * √X := by
    have s : (N.sqrt:ℝ) * N.sqrt ≤ N := by exact_mod_cast Nat.sqrt_le N
    nlinarith [Real.sqrt_nonneg X,Real.sq_sqrt xp.le]
  have l : (Nat.log 2 N:ℝ) ≤ 2 * log (2*X) := by
    have hu : (2:ℝ)^(Nat.log 2 N) ≤ (N:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
    have r := log_le_log (by positivity) (hu.trans hx)
    rw [log_pow] at r
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)]
  refine (Nat.cast_le (α:=ℝ) |>.mpr pc).trans ?_
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h l (by positivity) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

lemma recover_lambda_bound (hx : (N:ℝ) ≤ 2*X) (hn : n ≤ N) (lg : 0 ≤ log (2*X)) :
    Λ n ≤ log (2*X) := by
  by_cases e : n = 0
  · simpa [e] using lg
  exact ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log (by positivity)
    ((Nat.cast_le.mpr hn).trans hx))

lemma recover_product_bound (hx : (N:ℝ) ≤ 2*X) (hn : n ≤ N) (lg : 0 ≤ log (2*X)) :
    ‖(Λ n:ℂ) * (Λ (N-n):ℂ)‖ ≤ log (2*X)^2 := by
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,sq]
  exact mul_le_mul (recover_lambda_bound hx hn lg)
    (recover_lambda_bound hx (Nat.sub_le _ _) lg) ArithmeticFunction.vonMangoldt_nonneg lg

/-! ### RecoverSharp -/

def weightedColumn (N q a : ℕ) (f : ℝ → ℂ) :=
  ∑ n ∈ Icc 1 N with n ≡ a [MOD q], (Λ n:ℂ) * (Λ (N-n):ℂ) * f n

def sharpColumn (N q a : ℕ) (I : Set ℝ) :=
  weightedColumn N q a (I.indicator (fun _ => (1:ℂ)))

lemma recover_rep (N q a : ℕ) (I : Set ℝ) :
    (repOne N q a I:ℂ) = ∑ n ∈ Icc 1 N with n ≡ a [MOD q],
      if n.Prime ∧ (N-n).Prime then
        (Λ n:ℂ) * (Λ (N-n):ℂ) * I.indicator (fun _ => (1:ℂ)) (n:ℝ) else 0 := by
  rw [repOne,Complex.ofReal_sum,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n.Prime ∧ (N-n).Prime
  · simp only [h.1,h.2,true_and,primeWeight,ArithmeticFunction.vonMangoldt_apply_prime h.1,
      ArithmeticFunction.vonMangoldt_apply_prime h.2]
    by_cases m : n ≡ a [MOD q] <;> by_cases i : (n:ℝ) ∈ I <;> simp [m,i]
  · simp [h,← and_assoc]

/-- Remove both prime-power errors simultaneously, uniformly in the interval and class. -/
theorem recover_prime_power (hp : 0 < N) (hx : (N:ℝ) ≤ 2*X) (lg : 0 ≤ log (2*X))
    (q a : ℕ) (I : Set ℝ) :
    ‖(repOne N q a I:ℂ) - sharpColumn N q a I‖ ≤ 8 * √X * log (2*X)^3 := by
  rw [recover_rep,sharpColumn,weightedColumn,← sum_sub_distrib]
  let S := (Icc 1 N).filter fun n => n ≡ a [MOD q]
  let H := powerExceptions N
  have hc : (S ∩ H).card ≤ (powerExceptions N).card := card_le_card inter_subset_right
  refine le_trans (b := ∑ n ∈ S, if n ∈ H then log (2*X)^2 else 0) ?_ ?_
  · apply norm_sum_le_of_le
    intro n hn
    have le := (mem_Icc.mp (mem_filter.mp hn).1).2
    by_cases pr : n.Prime ∧ (N-n).Prime
    · rw [ite_eq_left pr, sub_self,norm_zero]; split <;> positivity
    rw [ite_eq_right pr,zero_sub,norm_neg]
    by_cases z : Λ n = 0
    · rw [z,Complex.ofReal_zero,zero_mul,zero_mul,norm_zero]; split <;> positivity
    by_cases t : Λ (N-n) = 0
    · rw [t,Complex.ofReal_zero,mul_zero,zero_mul,norm_zero]; split <;> positivity
    have bad : n ∈ H := by
      apply mem_union.mpr
      by_cases p : n.Prime
      · exact Or.inr (mem_image.mpr ⟨N-n,power_mem (Nat.sub_le _ _) (fun pn => pr ⟨p,pn⟩) t,
          Nat.sub_sub_self le⟩)
      · exact Or.inl (power_mem le p z)
    rw [ite_eq_left bad]
    by_cases ni : (n:ℝ) ∈ I
    · simpa [ni] using recover_product_bound hx le lg
    simp [ni,sq_nonneg]
  · rw [← sum_filter,show S.filter (fun n => n ∈ H) = S ∩ H by ext; simp,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (power_card hp hx))
      (sq_nonneg _)).trans_eq (by ring)

lemma recover_approx (hx : (N:ℝ) ≤ 2*X) (lg : 0 ≤ log (2*X))
    {f : ℝ → ℂ} {E : ℝ}
    (he : ∑ n ∈ Icc 1 N with n ≡ a [MOD q],
      ‖f n - I.indicator (fun _ => (1:ℂ)) (n:ℝ)‖ ≤ E) :
    ‖sharpColumn N q a I - weightedColumn N q a f‖ ≤ log (2*X)^2 * E := by
  rw [norm_sub_rev,sharpColumn,weightedColumn,weightedColumn,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun n hn => ?_
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (recover_product_bound hx (mem_Icc.mp
    (mem_filter.mp hn).1).2 lg) (norm_nonneg _)

/-! ### RecoverFourier -/

def recoverWeight (j : ℤ) := 2/(1+|(j:ℝ)|)
def recoverFreq (X : ℝ) (j : ℤ) := (j:ℝ)/(4*X)

def weightedMain (N q : ℕ) (f : ℝ → ℂ) :=
  ((singular N / admissibleCount N q:ℝ):ℂ) * ∫ y in (0:ℝ)..N, f y

theorem recover_finite (X : ℝ) (N q a R : ℕ) (c : ℤ → ℂ) :
    weightedColumn N q a (FejerPoly X R c) - weightedMain N q (FejerPoly X R c) =
      ∑ j ∈ FejerFreq R, c j *
        (fullLambda N q a (recoverFreq X j) - fullPrediction N q (recoverFreq X j)) := by
  have h (j : ℤ) (_ : j ∈ FejerFreq R) : IntervalIntegrable
      (fun y : ℝ => c j * e ((j:ℝ)/(4*X)*y)) volume 0 (N:ℝ) := by
    apply Continuous.intervalIntegrable
    unfold e
    fun_prop
  simp only [weightedColumn,weightedMain,FejerPoly,mul_sub,fullLambda,fullPrediction,
    recoverFreq,intervalIntegral.integral_finsetSum h,intervalIntegral.integral_const_mul,
    mul_sum,sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun n _ => by ring
  · exact sum_congr rfl fun j _ => by ring

theorem recover_poly_error {c : ℤ → ℂ} {E : ℤ → ℕ → ℕ → ℝ}
    (ec : ∀ j ∈ FejerFreq R, ‖c j‖ ≤ recoverWeight j)
    (he : ∀ j ∈ FejerFreq R, fullErrors (recoverFreq X j) X N q (E j N q))
    (ha : admissible N q a) :
    ‖weightedColumn N q a (FejerPoly X R c) - weightedMain N q (FejerPoly X R c)‖ ≤
      ∑ j ∈ FejerFreq R, recoverWeight j * E j N q := by
  rw [recover_finite]
  refine norm_sum_le_of_le _ fun j hj => ?_
  rw [norm_mul]
  exact mul_le_mul (ec j hj) (he j hj a ha) (norm_nonneg _) ((norm_nonneg _).trans (ec j hj))

lemma recover_density (hp : 0 < N) (hq : 0 < q) (ev : Even N) :
    ‖((singular N / admissibleCount N q:ℝ):ℂ)‖ ≤ mainArcScale N q := by
  rw [← mainArcCoeff_recover hp hq ev,norm_mul,norm_div,norm_pow,Complex.norm_natCast,
    Complex.norm_natCast,mainArcScale]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_tsum_le_tsum_norm (mainArcCoeff_abs hp q)).trans
    (Summable.tsum_le_tsum (fun l => ?_) (mainArcCoeff_abs hp q) (mainArcRankin_sum hp))
  by_cases h : l = 0
  · simp [h,mainArcRankin]
  exact (mainArcCoeff_norm N q l).trans (le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)))

lemma recover_scale (hp : 0 < N) (hq : 0 < q) :
    1 / (q:ℝ) ≤ mainArcScale N q := by
  have c : 1 ≤ mainArcH N := by
    have u := (mainArcRankin_sum hp).sum_le_tsum {1} (fun n _ => mainArcRankin_nonneg N n)
    simpa [mainArcRankin,(mainArcCoeff_mult N 1).map_one,mainArcH] using u
  have s : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hl : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ (q:ℝ)/(q.totient:ℝ)^2) c)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← sq]
  exact pow_le_pow_left₀ s.le hl _

/-! ### RecoverBudget -/

def recoverLoss (X : ℝ) := 1000 * (1 + log (2*X)^3)

lemma recoverLoss_log : LogBound recoverLoss :=
  (LogBound.const (by norm_num : (0:ℝ) ≤ 1000)).mul
    ((LogBound.const zero_le_one).add (LogBound.twice.pow 3))

lemma recover_loss_bounds (x1 : 1 ≤ X) (lg : 1 ≤ log (2*X)) :
    8 * √X * log (2*X)^3 + 100 * log (2*X)^2 ≤ recoverLoss X * √X ∧
    100 * (log (2*X)^2 + 1) ≤ recoverLoss X := by
  have u := Real.one_le_sqrt.mpr x1
  have v := pow_le_pow_right₀ lg (by decide : 2 ≤ 3)
  have h := le_mul_of_one_le_right (sq_nonneg (log (2*X))) u
  have k := mul_le_mul_of_nonneg_right v (Real.sqrt_nonneg X)
  unfold recoverLoss
  constructor <;> nlinarith [sq_nonneg (log (2*X))]

lemma recover_sparse (tp : 0 ≤ θ) (th : θ < 1/2) (dp : 0 ≤ D) :
    ∀ᶠ X : ℝ in atTop, ∀ q ∈ moduli X θ,
      recoverLoss X * √X ≤ 1/(q:ℝ) * (X/log X^D) := by
  obtain ⟨C,cp,h⟩ := recoverLoss_log
  filter_upwards [h,major_BV_range tp th cp dp,eventually_gt_atTop 1] with X l r x
  intro q hq
  have xp : 0 < X := by linarith
  have lp := log_pos x
  have p : 0 < q := (mem_Icc.mp hq).1
  have u : (q:ℝ) ≤ X^θ :=
    (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
  rw [one_div,← div_eq_inv_mul, le_div_iff₀' (by positivity),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul u l.2 l.1 (by positivity)).trans r.2.1) (Real.sqrt_nonneg X)).trans_eq ?_
  rw [div_mul_eq_mul_div,Real.mul_self_sqrt xp.le]

lemma recover_round {t : ℝ} (h : 1 ≤ t) :
    1 ≤ ⌊t⌋₊ ∧ t ≤ 4 * (⌊t⌋₊:ℝ) := by
  have h1 := (Nat.one_le_floor_iff t).mpr h
  have h2 : (1:ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast h1
  exact ⟨h1,by linarith [Nat.lt_floor_add_one t]⟩

/-- A fixed logarithmic bandwidth suffices for the two smoothing errors. -/
lemma recover_smooth (dp : 0 ≤ D) :
    ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
      ∀ᶠ X : ℝ in atTop, recoverLoss X * log X^D ≤ √(⌊log X^P⌋₊:ℝ) := by
  obtain ⟨C,cp,h⟩ := (LogBound.const (by norm_num : (0:ℝ) ≤ 2)).mul recoverLoss_log
  refine ⟨2*(C+D),by positivity,?_⟩
  intro P ph
  filter_upwards [h,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X l lg
  have lp : 0 < log X := by linarith
  have pp : 0 ≤ P := by linarith
  have r := (recover_round (Real.one_le_rpow lg pp)).2
  have s : 2 * (recoverLoss X * log X^D) ≤ √(log X^P) := by
    rw [← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_mul lp.le]
    refine (mul_le_mul_of_nonneg_right l.2 (by positivity : 0 ≤ log X^D)).trans ?_
    rw [← rpow_add lp]
    exact rpow_le_rpow_of_exponent_le lg (by linarith)
  have u := Real.sqrt_le_sqrt r
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)] at u
  linarith

/-! ### RecoverCost -/

def recoverCost (X D : ℝ) (N q : ℕ) := mainArcScale N q * (6*X/log X^D)

lemma recover_cost_pos (xp : 0 < X) (lp : 0 < log X) (D : ℝ) (N q : ℕ) :
    0 ≤ recoverCost X D N q :=
  mul_nonneg (mainArcScale_nonneg _ _) (by positivity)

theorem recover_cost (x1 : 1 < X) (lg : 1 ≤ log (2*X))
    (hp : 0 < N) (hq : 0 < q) (rp : 1 ≤ R)
    (sp : recoverLoss X * √X ≤ 1/(q:ℝ) * (X/log X^D))
    (sm : recoverLoss X * log X^D ≤ √(R:ℝ)) :
    8 * √X * log (2*X)^3 + log (2*X)^2 * (100 * (X / q / √(R:ℝ) + 1)) +
      mainArcScale N q * (100*X/√(R:ℝ)) ≤ recoverCost X D N q := by
  have xp : 0 < X := by linarith
  have lp := log_pos x1
  have l2 : 0 < log (2*X) := by linarith
  have r : 0 < (R:ℝ) := by exact_mod_cast rp
  have t := recover_scale hp hq
  have z := mainArcScale_nonneg N q
  obtain ⟨g,h⟩ := recover_loss_bounds x1.le lg
  have a := (g.trans sp).trans (mul_le_mul_of_nonneg_right t (by positivity))
  have b : 100*(log (2*X)^2 + 1) * (X/√(R:ℝ)) ≤ X/log X^D := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have u := (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ log X^D)).trans sm
    exact (show _ = X * (100*(log (2*X)^2+1)*log X^D) by ring).le.trans
      (mul_le_mul_of_nonneg_left u xp.le)
  have c := mul_le_mul_of_nonneg_left b z
  have d := mul_le_mul_of_nonneg_right t
    (by positivity : 0 ≤ 100*log (2*X)^2*(X/√(R:ℝ)))
  rw [show 1/(q:ℝ) * (100*log (2*X)^2*(X/√(R:ℝ))) =
      log (2*X)^2 * (100 * (X / q / √(R:ℝ))) by ring] at d
  unfold recoverCost
  have f := mul_nonneg z (by positivity : 0 ≤ X/log X^D)
  linear_combination a + c + d + 4*f

lemma recover_row_cost (x1 : 1 < X) (lg : 1 ≤ log X) (th : θ < 1/2)
    (D : ℝ) (hd : (mainArcExponent b:ℝ) + A ≤ D) (N : ℕ) :
    rowError X θ b (recoverCost X D) N ≤ mainArcRowWeight b N * (X/log X^A) := by
  have xp : 0 < X := by linarith
  have lp := log_pos x1
  have h := mainArcH_nonneg N
  have loss := mainArcLoss_pos b
  have hu : log X^(mainArcExponent b) * log X^A ≤ log X^D := by
    rw [← rpow_natCast,← rpow_add lp]
    exact rpow_le_rpow_of_exponent_le lg hd
  calc
    _ = (∑ q ∈ moduli X θ, tau q^b * ((q:ℝ)/(q.totient:ℝ)^2)) *
        (mainArcH N * (6*X/log X^D)) := by
      rw [rowError,sum_mul]
      exact sum_congr rfl fun q _ => by unfold tau recoverCost mainArcScale; ring
    _ ≤ (mainArcLoss b * log X^(mainArcExponent b)) * (mainArcH N *
        (6*X/(log X^(mainArcExponent b) * log X^A))) :=
      mul_le_mul (mainArcModulus_sum x1.le lg th b)
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hu) h)
        (by positivity) (by positivity)
    _ = (6 * mainArcLoss b * mainArcH N) * (X/log X^A) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

/-! ### RecoverMix -/

def recoverMix (R : ℕ) (E : ℤ → ℕ → ℕ → ℝ) (N q : ℕ) :=
  ∑ j ∈ FejerFreq R, recoverWeight j * E j N q

lemma recover_mix_eq (X θ b : ℝ) (E : ℤ → ℕ → ℕ → ℝ) (N R : ℕ) :
    rowError X θ b (recoverMix R E) N =
    ∑ j ∈ FejerFreq R, recoverWeight j * rowError X θ b (E j) N := by
  simp only [rowError,recoverMix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun q _ => by ring

lemma recover_weight_pos (j : ℤ) : 0 ≤ recoverWeight j := by
  unfold recoverWeight; positivity

lemma recover_mix_sq (R : ℕ) (f : ℤ → ℝ) :
    (∑ j ∈ FejerFreq R, recoverWeight j * f j)^2 ≤
      (∑ j ∈ FejerFreq R, recoverWeight j) *
      ∑ j ∈ FejerFreq R, recoverWeight j * f j ^ 2 := by
  have h (j : ℤ) : √(recoverWeight j) * (√(recoverWeight j) * f j) =
      recoverWeight j * f j := by rw [← mul_assoc,Real.mul_self_sqrt (recover_weight_pos _)]
  simpa only [h,mul_pow,Real.sq_sqrt (recover_weight_pos _)] using
    sum_mul_sq_le_sq_mul_sq (FejerFreq R) (fun j => √(recoverWeight j))
      (fun j => √(recoverWeight j) * f j)

lemma recover_mix_total (xp : 0 < X) {E : ℤ → ℕ → ℕ → ℝ}
    (h : ∀ j ∈ FejerFreq R, (∑ n ∈ rows X, rowError X θ b (E j) n ^ 2) ≤ X * B^2)
    (w : ∑ j ∈ FejerFreq R, recoverWeight j ≤ log X^2) :
    (∑ n ∈ rows X, rowError X θ b (recoverMix R E) n ^ 2) ≤ X * (log X^2 * B)^2 := by
  let W := ∑ j ∈ FejerFreq R, recoverWeight j
  have p : 0 ≤ W := sum_nonneg fun j _ => recover_weight_pos j
  simp_rw [recover_mix_eq]
  refine (sum_le_sum fun n _ => recover_mix_sq R (fun j => rowError X θ b (E j) n)).trans ?_
  rw [← mul_sum,sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ W * ∑ j ∈ FejerFreq R, recoverWeight j * (X*B^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (h j hj) (recover_weight_pos j)) p
    _ = X * (W * B)^2 := by rw [← sum_mul]; unfold W; ring
    _ ≤ _ := by
      rw [mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p w 2) (sq_nonneg _)) xp.le

lemma recover_weight_total (pp : 0 ≤ P) :
    ∀ᶠ X : ℝ in atTop, ∑ j ∈ FejerFreq ⌊log X^P⌋₊, recoverWeight j ≤ log X^2 := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (10*(1+P)))]
    with X lg
  have g : 1 ≤ log X := by linarith
  have lp : 0 < log X := by linarith
  have h := Real.one_le_rpow g pp
  have r := (recover_round h).1
  have u : 0 < (⌊log X^P⌋₊:ℝ) := by exact_mod_cast r
  have d := log_le_log u (Nat.floor_le (zero_le_one.trans h))
  rw [log_rpow lp] at d
  refine (fejer_weight_sum r).trans ?_
  have n := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos lp) pp
  nlinarith [mul_le_mul_of_nonneg_right lg lp.le]

lemma recover_mix_rows (xp : 0 < X) (lp : 0 < log X) (C : ℝ)
    (w : ∑ j ∈ FejerFreq R, recoverWeight j ≤ log X^2)
    (h : ∀ j ∈ FejerFreq R, rowEstimate (fullErrors (recoverFreq X j)) X θ b
      (C*X/log X^(A+2))) :
    ∃ E : ℤ → ℕ → ℕ → ℝ,
      (∀ j ∈ FejerFreq R, ∀ n ∈ rows X, ∀ q ∈ moduli X θ, 0 ≤ E j n q ∧
        fullErrors (recoverFreq X j) X n q (E j n q)) ∧
      ∑ n ∈ rows X, rowError X θ b (recoverMix R E) n ^ 2 ≤ X * (C*X/log X^A)^2 := by
  unfold rowEstimate at h
  choose! E he me using h
  refine ⟨E,he,(recover_mix_total xp me w).trans_eq ?_⟩
  rw [rpow_add lp,Real.rpow_two]
  field_simp

/-! ### RecoverWindow -/

/-- The interval coefficients may depend on the interval. All three majorants
    used in the row estimates are independent of that choice. -/
def WindowApprox (X : ℝ) (R N : ℕ) (I : Set ℝ) :=
  ∃ c : ℤ → ℂ, (∀ j ∈ FejerFreq R, ‖c j‖ ≤ recoverWeight j) ∧
    (∀ q a : ℕ, 0 < q → ∑ n ∈ Icc 1 N with n ≡ a [MOD q],
      ‖FejerPoly X R c n - I.indicator (fun _ => (1:ℂ)) (n:ℝ)‖ ≤
        100*(X / q / √(R:ℝ) + 1)) ∧
    ‖(∫ y in (0:ℝ)..N, FejerPoly X R c y) - (volume.real I : ℂ)‖ ≤ 100*X/√(R:ℝ)

lemma recover_main_error (hp : 0 < N) (hq : 0 < q) (ev : Even N)
    {f : ℝ → ℂ} {E : ℝ} (hi : ‖(∫ y in (0:ℝ)..N, f y) - (volume.real I : ℂ)‖ ≤ E) :
    ‖weightedMain N q f - (predicted N q I:ℂ)‖ ≤ mainArcScale N q * E := by
  rw [predicted,Complex.ofReal_mul,weightedMain,← mul_sub,norm_mul]
  exact mul_le_mul (recover_density hp hq ev) hi (norm_nonneg _) (mainArcScale_nonneg _ _)

lemma recover_triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem recover_one (x1 : 1 < X) (lg : 1 ≤ log (2*X))
    (hn : N ∈ rows X) (hq : 0 < q) (rp : 1 ≤ R)
    (sp : recoverLoss X * √X ≤ 1/(q:ℝ) * (X/log X^D))
    (sm : recoverLoss X * log X^D ≤ √(R:ℝ))
    (hw : ∀ I : Set ℝ, I.OrdConnected → I ⊆ Set.Ioo 0 (N:ℝ) → WindowApprox X R N I)
    {E : ℤ → ℕ → ℕ → ℝ}
    (he : ∀ j ∈ FejerFreq R, fullErrors (recoverFreq X j) X N q (E j N q)) :
    oneErrors X N q (recoverMix R E N q + recoverCost X D N q) := by
  intro a ha I ord sub
  obtain ⟨c,hc,hs,hi⟩ := hw I ord sub
  have hp : 0 < N := Nat.zero_le _ |>.trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hx := row_upper x1 hn
  have ll : 0 ≤ log (2*X) := by linarith
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
  refine ((recover_triangle _ (sharpColumn N q a I) _).trans (add_le_add
    (recover_prime_power hp hx ll q a I) ((recover_triangle _
      (weightedColumn N q a (FejerPoly X R c)) _).trans
    (add_le_add (recover_approx hx ll (hs q a hq)) ((recover_triangle _
      (weightedMain N q (FejerPoly X R c)) _).trans
    (add_le_add (recover_poly_error hc he ha)
      (recover_main_error hp hq (mem_filter.mp hn).2 hi))))))).trans ?_
  unfold recoverMix
  linarith only [recover_cost x1 lg hp hq rp sp sm]

/-! ### RecoverRows -/

def recoverConstant (C b : ℝ) := √(2*C^2+2*mainArcRowConstant b^2)

theorem recover_merge (x1 : 1 < X) (lg : 1 ≤ log X) (th : θ < 1/2)
    (hd : (mainArcExponent b:ℝ)+A ≤ D) (C : ℝ)
    {F : ℕ → ℕ → ℝ} (hF : ∀ n ∈ rows X, ∀ q ∈ moduli X θ, 0 ≤ F n q)
    (s : ∑ n ∈ rows X, rowError X θ b F n ^ 2 ≤ X * (C*X/log X^A)^2) :
    (∑ n ∈ rows X, rowError X θ b (fun n q => F n q + recoverCost X D n q) n ^ 2) ≤
      X * (recoverConstant C b * X/log X^A)^2 := by
  have xp : 0 < X := by linarith
  have lp := log_pos x1
  have p (n : ℕ) (hn : n ∈ rows X) : 0 ≤ rowError X θ b F n :=
    sum_nonneg fun q hq => mul_nonneg (by positivity) (hF n hn q hq)
  have d (n : ℕ) : 0 ≤ rowError X θ b (recoverCost X D) n :=
    sum_nonneg fun q _ => mul_nonneg (by positivity) (recover_cost_pos xp lp D n q)
  have m (n : ℕ) (hn : n ∈ rows X) :
      rowError X θ b (fun n q => F n q + recoverCost X D n q) n ^ 2 ≤
        2 * rowError X θ b F n ^ 2 + 2 * mainArcRowWeight b n ^ 2 * (X/log X^A)^2 := by
    have eq : rowError X θ b (fun n q => F n q + recoverCost X D n q) n =
        rowError X θ b F n + rowError X θ b (recoverCost X D) n := by
      simp only [rowError,mul_add,sum_add_distrib]
    rw [eq]
    refine (pow_le_pow_left₀ (add_nonneg (p n hn) (d n)) (add_le_add le_rfl
      (recover_row_cost x1 lg th D hd n)) 2).trans ?_
    linarith only [sq_nonneg (rowError X θ b F n - mainArcRowWeight b n * (X/log X^A))]
  refine (sum_le_sum m).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mainArcRowWeight_moment xp b)
      (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))).trans_eq ?_
  rw [recoverConstant,div_pow,mul_pow,div_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

def WindowRecovery : Prop :=
  ∀ {X : ℝ} {R N : ℕ} {I : Set ℝ}, 0 < X → 1 ≤ R → (N:ℝ) ≤ 2*X →
    I.OrdConnected → I ⊆ Set.Ioo 0 (N:ℝ) → WindowApprox X R N I

theorem recover_rows (win : WindowRecovery) (x1 : 1 < X) (lg : 1 ≤ log X)
    (th : θ < 1/2) (hd : (mainArcExponent b:ℝ)+A ≤ D) (rp : 1 ≤ R)
    (sp : ∀ q ∈ moduli X θ, recoverLoss X * √X ≤ 1/(q:ℝ) * (X/log X^D))
    (sm : recoverLoss X * log X^D ≤ √(R:ℝ))
    (w : ∑ j ∈ FejerFreq R, recoverWeight j ≤ log X^2)
    (C : ℝ)
    (h : ∀ j ∈ FejerFreq R, rowEstimate (fullErrors (recoverFreq X j)) X θ b
      (C*X/log X^(A+2))) :
    rowEstimate oneErrors X θ b (recoverConstant C b * X/log X^A) := by
  have xp : 0 < X := by linarith
  have lp := log_pos x1
  have l : 1 ≤ log (2*X) := lg.trans (log_le_log xp (by linarith))
  obtain ⟨E,he,me⟩ := recover_mix_rows xp lp C w h
  have nn (n : ℕ) (hn : n ∈ rows X) (q : ℕ) (hq : q ∈ moduli X θ) :
      0 ≤ recoverMix R E n q :=
    sum_nonneg fun j hj => mul_nonneg (recover_weight_pos j) (he j hj n hn q hq).1
  refine ⟨fun n q => recoverMix R E n q + recoverCost X D n q,?_,
    recover_merge x1 lg th hd C nn me⟩
  intro n hn q hq
  refine ⟨add_nonneg (nn n hn q hq) (recover_cost_pos xp lp D n q),?_⟩
  exact recover_one x1 l hn (mem_Icc.mp hq).1 rp (sp q hq) sm
    (fun _ ord sub => win xp rp (row_upper x1 hn) ord sub)
    (fun j hj => (he j hj n hn q hq).2)

/-! ### RecoverOutcome -/

/-- All interval choices stay inside their own (N,q) before taking the weighted sum.
    The bandwidth is chosen independently of X and may be increased arbitrarily. -/
theorem recover_outcome (win : WindowRecovery) (tp : 0 ≤ θ) (th : θ < 1/2)
    (ap : 0 < A) (b : ℝ) :
    ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → FullRowGoal θ A b P →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 1 < X ∧
        rowEstimate oneErrors X θ b (K*X/log X^A) := by
  let D := (mainArcExponent b:ℝ)+A
  have dp : 0 ≤ D := by unfold D; positivity
  obtain ⟨P₀,p,h⟩ := recover_smooth dp
  refine ⟨P₀,p,?_⟩
  rintro P ph ⟨C,cp,u⟩
  have pp := p.trans ph
  refine ⟨recoverConstant C b,by unfold recoverConstant; positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    recover_sparse tp th dp,h P ph,recover_weight_total pp,u] with X x lg sp sm w t
  have xp : 0 < X := by linarith
  have rp := (recover_round (Real.one_le_rpow lg pp)).1
  have rt : (⌊log X^P⌋₊:ℝ) ≤ log X^P := Nat.floor_le (by positivity)
  refine ⟨x,recover_rows win x lg th (le_refl D) rp sp sm w C ?_⟩
  exact fun j hj => t (recoverFreq X j) (fejer_frequency xp rt hj)

end

end GoldbachReview
end
