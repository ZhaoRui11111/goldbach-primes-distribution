import G12Progressions
import G14Truncation

/-! # 15　核的四次矩与算子界

合并有限部分和并给出算子界，对应式 (8) 和 (22)。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace GoldbachReview

open Finset
open MeasureTheory

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {X W : ℝ} {w : ℝ → ℂ}

/-! ### KernelMass -/

lemma kernel_integrable (hw : ContDiff ℝ ∞ w) (xp : 0 < X) (wp : 0 < W)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    Integrable (fun t => ‖∑ j ∈ s, c j * arcKernel hw X W j t‖^2) := by
  let H := transportMap (packetTest_smooth hw X W s c) (packetTest_off w X W s c)
  have p := (𝓕 H).memLp 2 volume
  have h := (memLp_two_iff_integrable_sq_norm p.aestronglyMeasurable).mp p
  simp_rw [kernel_synthesis,← transform_positive]
  exact h.comp_mul_left' (neg_ne_zero.mpr (div_pos wp xp).ne')

lemma norm_logTest (b : ∀ v, ‖w v‖ ≤ 1) (X W y : ℝ) :
    ‖logTest w X W y‖ ≤ 1 := by
  have t : 0 ≤ logWindow y := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have u : logWindow y ≤ 1 := (mul_le_of_le_one_left (smoothTransition.nonneg _)
    (smoothTransition.le_one _)).trans (smoothTransition.le_one _)
  rw [logTest,norm_mul,Complex.norm_real,Real.norm_of_nonneg t]
  exact (mul_le_of_le_one_left (norm_nonneg _) u).trans (b _)

lemma packet_density (hw : ContDiff ℝ ∞ w) (b : ∀ v, ‖w v‖ ≤ 1) (X W : ℝ)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    (∫ y : ℝ, ‖packetTest w X W s c y‖^2/(32*exp (32*y))) ≤
      exp 16 * ∑ j ∈ s, ‖c j‖^2 := by
  let D := fun y : ℝ => ‖packetTest w X W s c y‖^2/(32*exp (32*y))
  let P := harmonicSum s (fun j => -j) c
  have hd : Continuous D := by
    have h := (packetTest_smooth hw X W s c).continuous
    exact (h.norm.pow 2).div (by fun_prop) (fun _ => by positivity)
  have hp : Continuous P := by unfold P harmonicSum e; fun_prop
  have supp : Function.support D ⊆ Set.Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1) := by
    intro y hy
    have u : |y| < 1/2 := by
      by_contra! h
      apply hy
      unfold D
      rw [packetTest_off w X W s c y h]
      simp
    obtain ⟨i,j⟩ := _root_.abs_lt.mp u
    exact ⟨i,by linarith⟩
  have t := harmonic_parseval s (freq:=fun j => -j) neg_injective c (-(1/2:ℝ))
  rw [← intervalIntegral.integral_eq_integral_of_support_subset supp,← t,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith)
    (hd.intervalIntegrable _ _) ((continuous_const.mul (hp.norm.pow 2)).intervalIntegrable _ _) ?_
  intro y hy
  have l : 1 ≤ exp 16 * (32*exp (32*y)) := by
    rw [mul_left_comm,← exp_add]
    linarith [one_le_exp (show 0 ≤ 16+32*y by linarith [hy.1])]
  change ‖logTest w X W y * P y‖^2 / (32*exp (32*y)) ≤ exp 16 * ‖P y‖^2
  rw [div_le_iff₀ (by positivity),norm_mul,mul_pow,mul_right_comm (exp 16)]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_one₀ (norm_nonneg _) (norm_logTest b _ _ _)).trans l) (by positivity)

/-- Kernel part of (8), with the support scale W/X retained. -/
theorem kernel_mass (hw : ContDiff ℝ ∞ w) (b : ∀ v, ‖w v‖ ≤ 1)
    (xp : 0 < X) (wp : 0 < W) (s : Finset ℤ) (c : ℤ → ℂ) :
    (∫ t : ℝ, ‖∑ j ∈ s, c j * arcKernel hw X W j t‖^2) ≤
      (X/W * exp 16) * ∑ j ∈ s, ‖c j‖^2 := by
  simp_rw [kernel_synthesis]
  rw [offset_parseval (packetTest_smooth hw X W s c) (packetTest_off w X W s c)
    (div_pos wp xp),inv_div,mul_assoc]
  exact mul_le_mul_of_nonneg_left (packet_density hw b _ _ _ _) (by positivity)

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}

/-! ### ArcSquares -/

lemma source_orthogonal (q : ℕ) [NeZero q] (c : Source → ℂ) :
    (∑ u : ZMod q, ‖∑ z ∈ arcSources q, c z * arcChar q z u‖^2) =
      (q.totient : ℝ) * ∑ z ∈ arcSources q, ‖c z‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [sum_comm]
  have pe (w : Source) :
      (∑ u : ZMod q, c z * arcChar q z u * (conj (c w) * conj (arcChar q w u))) =
        c z * conj (c w) * (if arcChar q z = arcChar q w then (q.totient : ℂ) else 0) := by
    rw [← sum_zmod_mul_conj_eq (arcChar q z) (arcChar q w), mul_sum]
    apply sum_congr rfl
    intro u _
    rw [Complex.star_def]
    ring
  simp_rw [pe]
  rw [sum_eq_single z]
  · simp only [ite_true]; ring
  · intro w hw ne
    simp [show arcChar q z ≠ arcChar q w from fun h => ne (arcChar_inj q hw hz h.symm)]
  · exact fun h => False.elim (h hz)
theorem numerator_bound (q : ℕ) [NeZero q] (v : Source → ℂ) :
    (∑ a : ZMod q, ‖∑ s ∈ arcSources q, arcFactor q a.val s * v s‖^2) ≤
    ∑ s ∈ arcSources q, (s.1:ℝ)/q.totient * ‖v s‖^2 := by
  let c := fun s => shiftedGaussSum (arcChar q s)⁻¹ 1 / (q.totient:ℂ) * v s
  have eq (a : ZMod q) (s : Source) : arcFactor q a.val s * v s = c s * arcChar q s a := by
    unfold arcFactor c
    rw [ZMod.natCast_zmod_val]
    ring
  simp_rw [eq]
  rw [source_orthogonal,mul_sum]
  have p : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  refine sum_le_sum fun s hs => ?_
  simp only [c,norm_mul,norm_div,Complex.norm_natCast,mul_pow,div_pow]
  have h := pow_le_pow_left₀ (norm_nonneg _) (arcGauss_bound hs) 2
  rw [sq_sqrt (Nat.cast_nonneg _)] at h
  calc
    _ ≤ (q.totient:ℝ)*((s.1:ℝ)/q.totient^2 * ‖v s‖^2) := by gcongr
    _ = _ := by field_simp

theorem numerators_interval (q : ℕ) [NeZero q] (v : Source → ℂ) :
    (∑ a ∈ Icc 0 q, ‖∑ s ∈ arcSources q, arcFactor q a s * v s‖^2) ≤
    2*∑ s ∈ arcSources q, (s.1:ℝ)/q.totient * ‖v s‖^2 := by
  let g := fun a : ZMod q => ‖∑ s ∈ arcSources q, arcFactor q a.val s * v s‖^2
  have e : Icc 0 q = range (q+1) := by ext; simp
  have p (a : ℕ) : ‖∑ s ∈ arcSources q, arcFactor q a s * v s‖^2 = g a := by
    unfold g
    simp only [arcFactor,ZMod.natCast_zmod_val]
  simp_rw [p]
  rw [e,sum_range_succ]
  have t : (∑ a ∈ range q, g a) = ∑ a : ZMod q, g a := by
    symm
    exact sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt)
      (fun _ _ _ _ h => ZMod.val_injective _ h)
      (fun a ha => ⟨a,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp ha)⟩)
      (fun a _ => by rw [ZMod.natCast_zmod_val])
  rw [t,two_mul]
  have l : g q ≤ ∑ a : ZMod q, g a := single_le_sum
    (f:=g) (fun _ _ => sq_nonneg _) (mem_univ _)
  exact add_le_add (numerator_bound q v) (l.trans (numerator_bound q v))

/-! ### ArcOffset -/

def sourcePacket (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ) (b : SourcePoint → ℂ)
    (s : Source) (t : ℝ) := ∑ j ∈ S, b (s,j) * arcKernel hw X W j t

lemma packet_continuous (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ)
    (b : SourcePoint → ℂ) (s : Source) : Continuous (sourcePacket hw X W S b s) := by
  let c := fun j => b (s,j)
  let H := transportMap (packetTest_smooth hw X W S c) (packetTest_off w X W S c)
  have e : sourcePacket hw X W S b s = (fun t => 𝓕 H (-(W/X)*t)) := by
    ext t
    rw [sourcePacket,kernel_synthesis,← transform_positive]
    rfl
  rw [e]
  exact (𝓕 H).continuous.comp (continuous_const.mul continuous_id)

def sourceSeries (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ)
    (b : SourcePoint → ℂ) (q a : ℕ) [NeZero q] (t : ℝ) :=
  ∑ s ∈ arcSources q, arcFactor q a s * sourcePacket hw X W S b s t

def pointCost (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ)
    (b : SourcePoint → ℂ) (q : ℕ) (t : ℝ) :=
  2*∑ s ∈ arcSources q, (s.1:ℝ)/q.totient * ‖sourcePacket hw X W S b s t‖^2

lemma cost_integrable (hw : ContDiff ℝ ∞ w) (xp : 0 < X) (wp : 0 < W) (S : Finset ℤ)
    (b : SourcePoint → ℂ) (q : ℕ) : Integrable (pointCost hw X W S b q) := by
  exact (integrable_finsetSum _ (fun s _ =>
    (kernel_integrable hw xp wp S (fun j => b (s,j))).const_mul
      ((s.1:ℝ)/q.totient))).const_mul 2

lemma series_integrable (hw : ContDiff ℝ ∞ w) (xp : 0 < X) (wp : 0 < W)
    (S : Finset ℤ) (b : SourcePoint → ℂ) {a : ℕ} (ha : a ∈ Icc 0 q) :
    Integrable (fun t => ‖sourceSeries hw X W S b q a t‖^2) := by
  have h : Continuous (sourceSeries hw X W S b q a) :=
    continuous_finsetSum _ fun s _ => continuous_const.mul (packet_continuous hw X W S b s)
  refine (cost_integrable hw xp wp S b q).mono' ((h.norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (single_le_sum (f:=fun i => ‖sourceSeries hw X W S b q i t‖^2)
    (fun _ _ => sq_nonneg _) ha).trans
      (numerators_interval q (fun s => sourcePacket hw X W S b s t))

theorem offset_bound (hw : ContDiff ℝ ∞ w) (hb : ∀ v, ‖w v‖ ≤ 1)
    (xp : 0 < X) (wp : 0 < W) (S : Finset ℤ) (b : SourcePoint → ℂ) (q : ℕ) [NeZero q] :
    (∑ a ∈ Icc 0 q, ∫ t : ℝ, ‖sourceSeries hw X W S b q a t‖^2) ≤
    2*(X/W * exp 16) * ∑ s ∈ arcSources q, (s.1:ℝ)/q.totient *
      ∑ j ∈ S, ‖b (s,j)‖^2 := by
  rw [← integral_finsetSum _ (fun _ h => series_integrable hw xp wp S b h)]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (cost_integrable hw xp wp S b q) (Eventually.of_forall fun t =>
      numerators_interval q (fun s => sourcePacket hw X W S b s t))).trans ?_
  unfold pointCost sourcePacket
  rw [integral_const_mul,integral_finsetSum _ (fun s _ =>
    (kernel_integrable hw xp wp S (fun j => b (s,j))).const_mul ((s.1:ℝ)/q.totient)),
    mul_assoc,mul_sum (s:=arcSources q) (a:=X/W * exp 16)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
  intro s _
  rw [integral_const_mul,mul_left_comm (X/W * exp 16)]
  exact mul_le_mul_of_nonneg_left (kernel_mass hw hb xp wp S (fun j => b (s,j))) (by positivity)

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Real

/-! ### ArcFourthBand -/

variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}

variable {w : ℝ → ℂ} {W D t C : ℝ} {j : ℤ}

/-- A fixed window threshold. -/
def arcEdge := 64*2*3072*exp 64

lemma arcEdge_pos : 0 < arcEdge := by unfold arcEdge; positivity

lemma arcEdge_bound (xp : 0 < X) (wp : 0 ≤ W) (upper : W ≤ 3072*X) (off : |t| ≤ 2*F) :
    64*|t*(W/X)| * exp 64 ≤ arcEdge * F := by
  have h := (div_le_iff₀ xp).mpr upper
  rw [abs_mul,abs_of_nonneg (div_nonneg wp xp.le)]
  have p := mul_le_mul off h (div_nonneg wp xp.le) ((abs_nonneg _).trans off)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 64))
    (exp_pos _).le).trans_eq (by unfold arcEdge; ring)

theorem arcKernel_band (hw : ContDiff ℝ ∞ w) (p : ArcTwo (arcShift w X W) D)
    (xp : 0 < X) (wp : 0 ≤ W) (upper : W ≤ 3072*X) (off : |t| ≤ 2*F)
    (high : 1 + arcEdge*F ≤ |(j:ℝ)|) :
    ‖arcKernel hw X W j t‖ ≤ 2^67*D / (j:ℝ)^2 := by
  have a := arcEdge_bound xp wp upper off
  have b := arcEdge_pos
  have fp : 0 ≤ F := by linarith [abs_nonneg t]
  exact arcKernel_high hw p (by nlinarith) (by linarith)

def arcLowCost (D : ℝ) := (2^69 + 4*(2+arcEdge)^2) * D

theorem arcKernel_low (hw : ContDiff ℝ ∞ w) (p : ArcTwo (arcShift w X W) D)
    (xp : 0 < X) (wp : 0 ≤ W) (upper : W ≤ 3072*X)
    (off : t ∈ Set.Icc (-2:ℝ) 2) :
    ‖arcKernel hw X W j t‖ ≤ arcLowCost D / heightWeight j := by
  have dp := (norm_nonneg _).trans (p.bounds 4 (by constructor <;> norm_num)).1
  apply (le_div_iff₀ (by unfold heightWeight; positivity)).mpr
  rcases le_total (1 + arcEdge) |(j:ℝ)| with ge | le
  · have h : 1+arcEdge*1 ≤ |(j:ℝ)| := by simpa using ge
    have b := arcKernel_band hw p xp wp upper
      (show |t| ≤ 2*1 by simpa using (_root_.abs_le.mpr off)) h
    have a : 1 ≤ |(j:ℝ)| := by linarith [arcEdge_pos]
    have r : heightWeight j ≤ (j:ℝ)^2 * 4 := by
      unfold heightWeight
      nlinarith [sq_abs (j:ℝ),sq_nonneg (1-|(j:ℝ)|)]
    have u := (le_div_iff₀ (by rw [← sq_abs]; exact pow_pos (zero_lt_one.trans_le a) 2)).mp b
    refine (mul_le_mul_of_nonneg_left r (norm_nonneg _)).trans ?_
    rw [← mul_assoc,arcLowCost,add_mul]
    exact (mul_le_mul_of_nonneg_right u (by norm_num : (0:ℝ) ≤ 4)).trans
      ((show 2^67*D*4 = 2^69*D by ring).le.trans (le_add_of_nonneg_right (by positivity)))
  · rw [arcKernel_osc]
    have v := arc_plain (v:=fun x => LixiangAnalyticNumberTheory.SieveMethods.e (arcPhase j
      (t*(W/X)) x)) dp (fun _ hx => (p.bounds _ hx).1)
      (fun _ => LixiangAnalyticNumberTheory.SieveMethods.norm_e _)
    have l : heightWeight j ≤ (2+arcEdge)^2 :=
      pow_le_pow_left₀ (by positivity : 0 ≤ 1+|(j:ℝ)|) (by linarith) 2
    rw [arcLowCost,add_mul]
    exact (mul_le_mul v l (by unfold heightWeight; positivity) (by positivity)).trans
      ((show 4*D*(2+arcEdge)^2 = 4*(2+arcEdge)^2*D by ring).le.trans
        (le_add_of_nonneg_left (by positivity)))

theorem BoxSelection.arc_unit (b : BoxSelection s k a hc X 1 B δ θ ν σ A C)
    (xp : 1 < X) (hw : ContDiff ℝ ∞ w) (p : ArcTwo (arcShift w X (volumeScale s k)) D)
    (upper : volumeScale s k ≤ 3072*X) :
    arcRestTotal s k a hc X 1 B σ (arcKernel hw X (volumeScale s k))
      (volume.restrict (Set.Icc (-2:ℝ) 2)) ≤
      arcLoss X (4*arcLowCost D^4) * (log X ^ C * X^(-(ν+θ)/2)) := by
  refine b.arc_small xp ?_ (fun _ _ ht => arcKernel_low hw p (by linarith)
    (zero_le_one.trans (volume_one _ _)) upper ht)
  intro j
  have cp := packet_continuous hw X (volumeScale s k) {j} (fun _ => 1) ⟨1,1⟩
  have e : sourcePacket hw X (volumeScale s k) {j} (fun _ => 1) ⟨1,1⟩ =
      arcKernel hw X (volumeScale s k) j := by
    funext t
    simp [sourcePacket]
  rw [e] at cp
  exact cp.continuousOn

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Real LixiangAnalyticNumberTheory.SieveMethods

/-! ### ArcFourthFixed -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {X F A η : ℝ}

def fixedSources (Q : ℕ) : Finset Source :=
  (Icc 1 Q).sigma fun q => (univ : Finset (DirichletCharacter ℂ q)).filter
    (fun χ => χ.IsPrimitive)

lemma fixedSources_mem {Q : ℕ} {z : Source} :
    z ∈ fixedSources Q ↔ (1 ≤ z.1 ∧ z.1 ≤ Q) ∧ z.2.IsPrimitive := by
  simp only [fixedSources,mem_sigma,mem_Icc,mem_filter,mem_univ,true_and]

def twistHeight (a : ℕ → ℂ) (j : ℤ) (n : ℕ) := a n * e (log n / 32 * j)

lemma twistHeight_mass (a : ℕ → ℂ) (j : ℤ) (N : ℕ) :
    lineMass (twistHeight a j) N = lineMass a N := by
  simp only [lineMass,twistHeight,norm_mul,norm_e,mul_one]

lemma twistHeight_zero (a : ℕ → ℂ) (j : ℤ) (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    arithSample (twistHeight a j) N χ 0 = arithSample a N χ j := by
  refine sum_congr rfl fun n _ => ?_
  simp only [twistHeight,Int.cast_zero,mul_zero,e_zero,mul_one]
  ring

theorem fixed_conductors (hs : s.card ≤ 10) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (Q : ℕ) (j : ℤ) :
    (∑ z ∈ fixedSources Q, ‖sourceEval s k f c (z,j)‖^2) ≤
    sieveConst * ((lastIndex s k:ℝ)+Q^2) * lineMass (commonCoeffs s k f c) (lastIndex s k) := by
  let a := commonCoeffs s k f c
  let N := lastIndex s k
  have band (n : ℕ) (hn : n ∈ Icc 1 N) (nz : twistHeight a j n ≠ 0) :
      |log (volumeScale s k)-log n| ≤ 10*log 2 := by
    have h : a n ≠ 0 := left_ne_zero_of_mul nz
    rw [abs_sub_comm]
    exact box_log (c:=c) (f:=f) hs (mem_Icc.mp hn).1 (by simpa [a,commonCoeffs] using h)
  have b := conductor_sieve (twistHeight a j) Q le_rfl band
  rw [twistHeight_mass,Nat.cast_one,mul_one] at b
  refine le_trans ?_ b
  rw [fixedSources,sum_sigma,allConductors]
  refine sum_le_sum fun q _ => sum_le_sum fun χ _ => ?_
  refine le_trans ?_ (single_le_sum (f:=fun i => ‖arithSample (twistHeight a j) N χ i‖^2)
    (fun _ _ => sq_nonneg _) (show (0:ℤ) ∈ Icc (-(1:ℕ):ℤ) (1:ℕ) by simp))
  rw [twistHeight_zero,sourceEval,← box_transform (N:=N) _ (Nat.le_ceil _),sampleTransform,
    weightedSum_apply,arithSample]
  simp only [a,commonCoeffs,phase,wave,ch,mul_assoc]
  exact le_rfl

def fixedLoss (X : ℝ) := sieveConst * (8388608+1) * 8388608 * meanLoss X

/-- A uniform single-height coefficient bound. The integer j can lie
    arbitrarily far outside the low-frequency window. -/
theorem fixed_source_mass (hs : s.card ≤ 10) (act : Active s k X η)
    (a : LogBudget X A) (ax : A ≤ X) (x : 8388608 ≤ X) (fp : 1 ≤ F)
    (kind : ∀ i ∈ s, InputKind (muCut X) (f i)) (c : Cutoff) (j : ℤ) :
    (∑ z ∈ fixedSources (maxSource X F), ‖sourceCoeff s k f c X (z,j)‖^2) ≤ fixedLoss X := by
  have xp : 0 < X := by linarith
  have h : (maxSource X F:ℝ) ≤ X^(1/2:ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) fp).trans (from_window a.scale fp le_rfl)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  rw [← sqrt_eq_rpow,sq_sqrt xp.le] at hsq
  have u := add_le_add (active_last hs act xp) hsq
  have m := active_common_mass hs act a ax x kind c
  have sp := sieveConst_pos
  simp only [sourceCoeff_norm xp,div_pow,← sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (fixed_conductors hs k f c _ j).trans ?_
  have mp : 0 ≤ lineMass (commonCoeffs s k f c) (lastIndex s k) := by
    unfold lineMass; positivity
  exact (mul_le_mul (mul_le_mul_of_nonneg_left u sp.le) m mp
    (by positivity)).trans_eq (by unfold fixedLoss; ring)

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Filter

/-! ### ArcFourthReciprocal -/

abbrev ArcOutside (J : ℕ) := {j : ℤ // j ∉ Icc (-(J:ℤ)) (J:ℤ)}

variable {J : ℕ}

lemma arc_inv_one {ι : Type*} (jp : 1 ≤ J) (S : Finset ι) (g : ι → ℕ)
    (inj : Set.InjOn g (S : Set ι)) (b : ∀ j ∈ S, J < g j) :
    (∑ j ∈ S, 1/(g j:ℝ)^2) ≤ 1/(J:ℝ) := by
  let u : ι → ℕ := fun i => g i-1
  let N := J + S.sup g
  have inj' : Set.InjOn u (S : Set ι) := by
    intro i hi j hj e
    have a := b i hi
    have c := b j hj
    apply inj hi hj
    unfold u at e
    omega
  have sub : S.image u ⊆ Ico J N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have t := le_sup (f:=g) hj
    have a := b j hj
    rw [mem_Ico]
    unfold u N
    omega
  let G : ℕ → ℝ := fun n => -(1/(n:ℝ))
  have p (n : ℕ) (hn : n ∈ Ico J N) :
      1/((n:ℝ)+1)^2 ≤ G (n+1) - G n := by
    have h : 0 < (n:ℝ) := Nat.cast_pos.mpr (jp.trans (mem_Ico.mp hn).1)
    unfold G
    push_cast
    field_simp
    linarith
  calc
    _ = ∑ n ∈ S.image u, 1/((n:ℝ)+1)^2 := by
      rw [sum_image inj']
      refine sum_congr rfl fun i hi => ?_
      have t : u i + 1 = g i := Nat.sub_add_cancel (by have := b i hi; omega)
      rw [← Nat.cast_add_one,t]
    _ ≤ ∑ n ∈ Ico J N, 1/((n:ℝ)+1)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ n ∈ Ico J N, (G (n+1)-G n) := sum_le_sum p
    _ ≤ _ := by
      rw [sum_Ico_sub _ (by unfold N; omega)]
      unfold G
      linarith [show 0 ≤ 1/(N:ℝ) by positivity]

lemma arc_outside_abs (j : ArcOutside J) : J < (j:ℤ).natAbs := by
  have h := j.property
  rw [mem_Icc] at h
  omega

lemma arc_inv_both (jp : 1 ≤ J) (S : Finset (ArcOutside J)) :
    (∑ j ∈ S, 1/((j:ℤ):ℝ)^2) ≤ 2/(J:ℝ) := by
  let g : ArcOutside J → ℕ := fun j => (j:ℤ).natAbs
  have h (j : ArcOutside J) : ((j:ℤ):ℝ)^2 = (g j:ℝ)^2 := by
    have e : (g j:ℝ) = |((j:ℤ):ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      simp [g]
    rw [e,sq_abs]
  simp_rw [h]
  rw [← sum_filter_add_sum_filter_not S (fun j => 0 ≤ (j:ℤ)),
    show 2/(J:ℝ) = 1/(J:ℝ) + 1/(J:ℝ) by ring]
  refine add_le_add (arc_inv_one jp _ g ?_ (fun j _ => arc_outside_abs j))
    (arc_inv_one jp _ g ?_ (fun j _ => arc_outside_abs j))
  all_goals
    intro i hi j hj e
    have a := (mem_filter.mp hi).2
    have c := (mem_filter.mp hj).2
    apply Subtype.ext
    unfold g at e
    omega

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Filter

/-! ### ArcFourthFatou -/

lemma arc_fatou {ι:Type*} [Countable ι] {μ:Measure ℝ} {f:Finset ι → ℝ → ℝ} {H:ℝ→ℝ} {C:ℝ}
    (cp:0≤C) (fp: ∀ S x, 0 ≤ f S x) (hp:∀ x,0≤H x)
    (fi:∀ S,Integrable (f S) μ) (b:∀ S, (∫ x, f S x ∂μ) ≤ C)
    (l:∀ᵐ x ∂μ, Tendsto (fun S => f S x) atTop (nhds (H x))) :
    Integrable H μ ∧ (∫ x, H x ∂μ) ≤ C := by
  have m : AEStronglyMeasurable H μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun S => (fi S).1) l
  have p : 0 ≤ᵐ[μ] H := Eventually.of_forall hp
  have e : (∫⁻ x, ENNReal.ofReal (H x) ∂μ) ≤ ENNReal.ofReal C := by
    let g := fun S x => ENNReal.ofReal (f S x)
    have gm : ∀ S, AEMeasurable (g S) μ := fun S => (fi S).aemeasurable.ennreal_ofReal
    have eq : (fun x => ENNReal.ofReal (H x)) =ᵐ[μ] (fun x => liminf (fun S => g S x) atTop) := by
      filter_upwards [l] with x hx
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
    refine (lintegral_congr_ae eq).trans_le ((lintegral_liminf_le' (u:=atTop) gm).trans ?_)
    refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun S => ?_))
    rw [show (∫⁻ x, g S x ∂μ) = ENNReal.ofReal (∫ x, f S x ∂μ) from
      (ofReal_integral_eq_lintegral_ofReal (fi S) (Eventually.of_forall (fp S))).symm]
    exact ENNReal.ofReal_le_ofReal (b S)
  have i : Integrable H μ :=
    ⟨m,(hasFiniteIntegral_iff_ofReal p).mpr (lt_of_le_of_lt e ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i p] at e
  exact ⟨i,(ENNReal.ofReal_le_ofReal_iff cp).mp e⟩

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Filter
variable {J : ℕ} {X A : ℝ} {h : ℤ → ℝ → ℂ} {μ : Measure ℝ}

/-! ### ArcFourthPartial -/

lemma arc_outside_ne (j : ArcOutside J) : ((j:ℤ):ℝ) ≠ 0 := by
  have a := arc_outside_abs j
  exact_mod_cast (show (j:ℤ) ≠ 0 by omega)

def arcTailPart (h : ℤ → ℝ → ℂ) (S : Finset (ArcOutside J)) (x : ℝ) :=
  (∑ j ∈ S, ‖h j x‖)^2

lemma arc_tail_part_le (h : ℤ → ℝ → ℂ) (jp : 1 ≤ J) (S : Finset (ArcOutside J)) (x : ℝ) :
    arcTailPart h S x ≤ (2/(J:ℝ)) * ∑ j ∈ S, ((j:ℤ):ℝ)^2 * ‖h j x‖^2 := by
  have r := sum_mul_sq_le_sq_mul_sq S (fun j => 1/((j:ℤ):ℝ)) (fun j => ((j:ℤ):ℝ)*‖h j x‖)
  have e (j : ArcOutside J) : 1/((j:ℤ):ℝ) * (((j:ℤ):ℝ) * ‖h j x‖) = ‖h j x‖ := by
    rw [one_div,inv_mul_cancel_left₀ (arc_outside_ne j)]
  simp only [e,div_pow,one_pow,mul_pow] at r
  exact r.trans (mul_le_mul_of_nonneg_right (arc_inv_both jp S) (by positivity))

lemma arc_tail_part (jp : 1 ≤ J) (xp : 0 < X) (ap : 0 ≤ A)
    (hi : ∀ j : ArcOutside J, Integrable (fun x => ‖h j x‖^2) μ)
    (hb : ∀ j : ArcOutside J, X * (∫ x, ‖h j x‖^2 ∂μ) ≤ A/((j:ℤ):ℝ)^4)
    (S : Finset (ArcOutside J)) :
    Integrable (arcTailPart h S) μ ∧ X * (∫ x, arcTailPart h S x ∂μ) ≤ 4*A/(J:ℝ)^2 := by
  have hm (j : ArcOutside J) : AEMeasurable (fun x => ‖h j x‖) μ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using (hi j).aemeasurable.sqrt
  have hs : AEStronglyMeasurable (fun x => ∑ j ∈ S, ‖h j x‖) μ := by
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty]; exact aestronglyMeasurable_const
    | @insert a S ha ih =>
      simp only [sum_insert ha]
      exact (hm a).aestronglyMeasurable.add ih
  have hSm : AEStronglyMeasurable (arcTailPart h S) μ :=
    (hs.aemeasurable.pow_const 2).aestronglyMeasurable
  have g (j : ArcOutside J) (_hj : j ∈ S) :
      Integrable (fun x => ((j:ℤ):ℝ)^2 * ‖h j x‖^2) μ := (hi j).const_mul _
  have gm : Integrable (fun x => (2/(J:ℝ)) * ∑ j ∈ S, ((j:ℤ):ℝ)^2 * ‖h j x‖^2) μ :=
    (integrable_finsetSum _ g).const_mul _
  have p (x : ℝ) : 0 ≤ arcTailPart h S x := sq_nonneg _
  have i := gm.mono' hSm (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (p x)]
    exact arc_tail_part_le h jp S x)
  refine ⟨i, (mul_le_mul_of_nonneg_left
    (integral_mono i gm (arc_tail_part_le h jp S)) xp.le).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ g]
  simp_rw [integral_const_mul]
  rw [mul_left_comm X,Finset.mul_sum]
  have q (j : ArcOutside J) (_hj : j ∈ S) :
      X * (((j:ℤ):ℝ)^2 * ∫ x, ‖h j x‖^2 ∂μ) ≤ A * (1/((j:ℤ):ℝ)^2) := by
    rw [mul_left_comm X]
    exact (mul_le_mul_of_nonneg_left (hb j) (sq_nonneg _)).trans_eq (by
      have hz := arc_outside_ne j
      field_simp)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum q) (by positivity : 0 ≤ 2/(J:ℝ))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (arc_inv_both jp S) ap)
    (by positivity : 0 ≤ 2/(J:ℝ))).trans_eq (by ring)

end

section
open scoped Classical ComplexConjugate Pointwise ContDiff
open Filter
variable {J : ℕ} {X A : ℝ} {h : ℤ → ℝ → ℂ}

/-! ### ArcFourthSum -/

/-- Absolute summation of the high-frequency tail preserves a square gain in the cutoff. -/
theorem arc_tail_abs (jp : 1 ≤ J) (xp : 0 < X) (ap : 0 ≤ A)
    (hs : ∀ x ∈ Set.Ioc (0:ℝ) 1, Summable (fun j : ArcOutside J => h j x))
    (hi : ∀ j : ℤ, j ∉ Icc (-(J:ℤ)) (J:ℤ) →
      IntegrableOn (fun x => ‖h j x‖^2) (Set.Ioc (0:ℝ) 1))
    (hb : ∀ j : ℤ, j ∉ Icc (-(J:ℤ)) (J:ℤ) →
      X * (∫ x in Set.Ioc (0:ℝ) 1, ‖h j x‖^2) ≤ A/(j:ℝ)^4) :
    IntegrableOn (fun x => (∑' j : ArcOutside J, ‖h j x‖)^2) (Set.Ioc (0:ℝ) 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, (∑' j : ArcOutside J, ‖h j x‖)^2) ≤ 4*A/(J:ℝ)^2 := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have tend : ∀ᵐ x ∂μ, Tendsto (fun S : Finset (ArcOutside J) => arcTailPart h S x) atTop
      (nhds ((∑' j : ArcOutside J, ‖h j x‖)^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have a : Tendsto (fun S : Finset (ArcOutside J) => ∑ j ∈ S, ‖h j x‖) atTop
        (nhds (∑' j : ArcOutside J, ‖h j x‖)) := (hs x hx).norm.hasSum
    exact a.pow 2
  have partialBound := arc_tail_part (h:=h) (μ:=μ) jp xp ap
    (fun j => hi j j.property) (fun j => hb j j.property)
  obtain ⟨i,b⟩ := arc_fatou (f:=fun S => arcTailPart h S) (μ:=μ)
    (H:=fun x => (∑' j : ArcOutside J, ‖h j x‖)^2)
    (show 0 ≤ 4*A/(J:ℝ)^2/X by positivity)
    (fun S x => sq_nonneg _) (fun x => sq_nonneg _) (fun S => (partialBound S).1)
    (fun S => (le_div_iff₀ xp).mpr (by rw [mul_comm]; exact (partialBound S).2)) tend
  refine ⟨i, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ xp).mp b

theorem arc_tail_sum (jp : 1 ≤ J) (xp : 0 < X) (ap : 0 ≤ A)
    (hs : ∀ x ∈ Set.Ioc (0:ℝ) 1, Summable (fun j : ArcOutside J => h j x))
    (hi : ∀ j : ℤ, j ∉ Icc (-(J:ℤ)) (J:ℤ) →
      IntegrableOn (fun x => ‖h j x‖^2) (Set.Ioc (0:ℝ) 1))
    (hb : ∀ j : ℤ, j ∉ Icc (-(J:ℤ)) (J:ℤ) →
      X * (∫ x in Set.Ioc (0:ℝ) 1, ‖h j x‖^2) ≤ A/(j:ℝ)^4) :
    ∃ H : ℝ → ℝ, IntegrableOn H (Set.Ioc (0:ℝ) 1) ∧
    (∀ x ∈ Set.Ioc (0:ℝ) 1, ‖∑' j : ArcOutside J, h j x‖^2 ≤ H x) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, H x) ≤ 4*A/(J:ℝ)^2 := by
  obtain ⟨i,b⟩ := arc_tail_abs jp xp ap hs hi hb
  refine ⟨_,i,fun x hx => ?_,b⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm (hs x hx).norm) _

end

section
open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open Filter
variable {q : ℕ} [NeZero q] {X F B W : ℝ} {w : ℝ → ℂ}

/-! ### SourceAverage -/

def srcLoss (q : ℕ) (J : ℕ) (b : SourcePoint → ℂ) :=
  ∑ s ∈ arcSources q, (s.1:ℝ)/q.totient * ∑ j ∈ Icc (-(J:ℤ)) (J:ℤ), ‖b (s,j)‖^2

lemma srcLoss_eq (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) (B : ℝ)
    (b : SourcePoint → ℂ) :
    srcLoss q (windowHeight X F B) b =
    ∑ z ∈ fullWindow X F B with z.1.1 ∣ q, (z.1.1:ℝ)/q.totient * ‖b z‖^2 := by
  rw [arcWindow_filter fp big B,sum_product,srcLoss]
  simp only [mul_sum]

theorem source_average (x : 1 < X) (fp : 1 ≤ F) (B : ℝ) (b : SourcePoint → ℂ) :
    (∑ q ∈ Icc 1 (maxSource X F), srcLoss q (windowHeight X F B) b) ≤
      6*(1+log X)^2 * ∑ z ∈ fullWindow X F B, ‖b z‖^2 := by
  let Q := maxSource X F
  have pq : (Q:ℝ) ≤ X :=
    (le_mul_of_one_le_right (Nat.cast_nonneg Q) fp).trans
      ((from_window x fp le_rfl).trans (rpow_le_self_of_one_le x.le (by norm_num)))
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ z ∈ fullWindow X F B with z.1.1 ∣ q,
        (z.1.1:ℝ)/q.totient * ‖b z‖^2 := by
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨l,u⟩ := mem_Icc.mp hq
      let inst : NeZero q := ⟨Nat.ne_of_gt l⟩
      exact srcLoss_eq fp (from_window x fp u) B b
    _ ≤ _ := by
      simp only [sum_filter]
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun z hz => ?_
      have h := totient_multiples x.le pq (conductor_mem.mp hz).1.1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
      rw [sum_filter,sum_mul]
      simp only [ite_mul,zero_mul,le_refl]

/-! ### CircleOperator -/

def branchSeries (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ) (b : SourcePoint → ℂ)
    (q a : ℕ) (x : ℝ) :=
  if _h : NeZero q then sourceSeries hw X W S b q a (arcOffsetX X (q,a) x) else 0

lemma branch_series_eq (hw : ContDiff ℝ ∞ w) (X W : ℝ) (S : Finset ℤ)
    (b : SourcePoint → ℂ) (a : ℕ) (x : ℝ) :
    branchSeries hw X W S b q a x =
      sourceSeries hw X W S b q a (arcOffsetX X (q,a) x) :=
  dite_eq_left (show NeZero q from inferInstance)

def freqRange (X F B : ℝ) :=
  Icc (-(windowHeight X F B:ℤ)) (windowHeight X F B:ℤ)

def arcOperator (hw : ContDiff ℝ ∞ w) (X W B : ℝ) (i : ℕ) (b : SourcePoint → ℂ) (x : ℝ) :=
  ∑ p ∈ arcList X, (scaleTile X p i).indicator
    (branchSeries hw X W (freqRange X (2^i) B) b p.1 p.2) x

lemma branch_eq_window (hw : ContDiff ℝ ∞ w) (W B : ℝ) (b : SourcePoint → ℂ)
    (a : ℕ) (x : ℝ) (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) :
    branchSeries hw X W (freqRange X F B) b q a x =
      arcWindow q a (fullWindow X F B) b (arcKernel hw X W) (arcOffsetX X (q,a) x) := by
  rw [branch_series_eq,arcWindow_eq fp big]
  rfl

lemma on_tile (hw : ContDiff ℝ ∞ w) (x1 : 1 ≤ X) (W B : ℝ) (i : ℕ)
    (b : SourcePoint → ℂ) {p : ArcIndex} {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ arcList X) (t : x ∈ scaleTile X p i) :
    arcOperator hw X W B i b x = branchSeries hw X W (freqRange X (2^i) B) b p.1 p.2 x := by
  unfold arcOperator
  rw [sum_eq_single_of_mem p hp,Set.indicator_of_mem t]
  exact fun z hz ne => Set.indicator_of_notMem
    (fun m => ne (tile_unique x1 hx hp t hz m).1) _

lemma arcOperator_measurable (hw : ContDiff ℝ ∞ w) (X W B : ℝ) (i : ℕ)
    (b : SourcePoint → ℂ) : Measurable (arcOperator hw X W B i b) := by
  unfold arcOperator
  refine Finset.measurable_fun_sum _ fun p hp => ?_
  have h := (arcList_iff.mp hp).1.1
  let inst : NeZero p.1 := ⟨Nat.ne_of_gt h⟩
  refine Measurable.indicator ?_ (tile_measurable _ _ _)
  have c : Continuous (sourceSeries hw X W (freqRange X (2^i) B) b p.1 p.2) :=
    continuous_finsetSum _ fun s _ => continuous_const.mul (packet_continuous hw _ _ _ _ s)
  simp only [funext (branch_series_eq (q:=p.1) hw X W (freqRange X (2^i) B) b p.2)]
  exact c.measurable.comp (show Measurable (arcOffsetX X (p.1,p.2)) by unfold arcOffsetX; fun_prop)

/-! ### OperatorMajorant -/

def branchSum (hw : ContDiff ℝ ∞ w) (X W F B : ℝ) (b : SourcePoint → ℂ)
    (q : ℕ) (x : ℝ) := ∑ a ∈ Icc 0 q, ‖branchSeries hw X W (freqRange X F B) b q a x‖^2

lemma shift_series_integrable (hw : ContDiff ℝ ∞ w) (xp : 0 < X) (wp : 0 < W)
    (S : Finset ℤ) (b : SourcePoint → ℂ) {a : ℕ} (h : a ∈ Icc 0 q) :
    Integrable (fun x => ‖branchSeries hw X W S b q a x‖^2) := by
  simp_rw [branch_series_eq]
  exact ((series_integrable hw xp wp S b h).comp_mul_left' xp.ne').comp_sub_right _

lemma branchSum_integrable (hw : ContDiff ℝ ∞ w) (xp : 0 < X) (wp : 0 < W)
    (F B : ℝ) (b : SourcePoint → ℂ) {q : ℕ} (qp : 1 ≤ q) :
    Integrable (branchSum hw X W F B b q) := by
  let inst : NeZero q := ⟨Nat.ne_of_gt qp⟩
  exact integrable_finsetSum _ fun _ h => shift_series_integrable hw xp wp _ b h

lemma shift_series (hw : ContDiff ℝ ∞ w) (xp : 0 < X)
    (S : Finset ℤ) (b : SourcePoint → ℂ) (a : ℕ) :
    X * (∫ x : ℝ, ‖branchSeries hw X W S b q a x‖^2) =
      ∫ t : ℝ, ‖sourceSeries hw X W S b q a t‖^2 := by
  let g := fun t => ‖sourceSeries hw X W S b q a t‖^2
  simp_rw [branch_series_eq]
  change X * (∫ x : ℝ, g (X*(x-(a:ℝ)/q))) = ∫ t : ℝ, g t
  rw [integral_sub_right_eq_self (fun z => g (X*z)),Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr xp),smul_eq_mul,← mul_assoc,mul_inv_cancel₀ xp.ne',one_mul]

theorem branch_sum_bound (hw : ContDiff ℝ ∞ w) (hb : ∀ v, ‖w v‖ ≤ 1)
    (xp : 0 < X) (wp : 0 < W) (F B : ℝ) (b : SourcePoint → ℂ) (q : ℕ) (qp : 1 ≤ q) :
    X * (∫ x : ℝ, branchSum hw X W F B b q x) ≤
      2*(X/W * exp 16) * srcLoss q (windowHeight X F B) b := by
  let inst : NeZero q := ⟨Nat.ne_of_gt qp⟩
  unfold branchSum
  rw [integral_finsetSum _ (fun _ h => shift_series_integrable hw xp wp _ b h),mul_sum]
  simp_rw [shift_series hw xp]
  exact offset_bound hw hb xp wp (freqRange X F B) b q

lemma operator_point (hw : ContDiff ℝ ∞ w) (x1 : 1 < X) (W B : ℝ) (i : ℕ)
    (b : SourcePoint → ℂ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖arcOperator hw X W B i b x‖^2 ≤
    ∑ q ∈ Icc 1 (maxSource X (2^i)), branchSum hw X W (2^i) B b q x := by
  have nn : ∀ q, 0 ≤ branchSum hw X W (2^i) B b q x :=
    fun _ => sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : ∃ p ∈ arcList X, x ∈ scaleTile X p i
  · obtain ⟨p,hp,t⟩ := h
    have l := arcList_iff.mp hp
    have u : (p.1:ℝ) * 2^i ≤ X^(1/2:ℝ) := by rw [← sqrt_eq_rpow]; exact tile_size hp t
    have m : p.1 ∈ Icc 1 (maxSource X (2^i)) :=
      mem_Icc.mpr ⟨l.1.1,Nat.le_floor ((le_div_iff₀ (by positivity)).mpr u)⟩
    rw [on_tile hw x1.le W B i b hx hp t]
    refine le_trans ?_ (single_le_sum (fun q _ => nn q) m)
    exact single_le_sum (f:=fun a => ‖branchSeries hw X W (freqRange X (2^i) B) b p.1 a x‖^2)
      (fun _ _ => sq_nonneg _) (mem_Icc.mpr ⟨Nat.zero_le _,l.2.1⟩)
  · push Not at h
    have z : arcOperator hw X W B i b x = 0 :=
      sum_eq_zero fun p hp => Set.indicator_of_notMem (h p hp) _
    rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun q _ => nn q

/-! ### OperatorBound -/

def operatorCost (X W : ℝ) := 12*(X/W)*exp 16*(1+log X)^2

lemma operator_integrable (hw : ContDiff ℝ ∞ w) (x : 1 < X) (wp : 0 < W)
    (B : ℝ) (i : ℕ) (b : SourcePoint → ℂ) :
    IntegrableOn (fun y => ‖arcOperator hw X W B i b y‖^2) (Set.Ioc 0 1) := by
  have xp : 0 < X := by linarith
  let Q := maxSource X (2^i)
  have g : Integrable (fun y => ∑ q ∈ Icc 1 Q, branchSum hw X W (2^i) B b q y) :=
    integrable_finsetSum _ fun _ h => branchSum_integrable hw xp wp _ _ _ (mem_Icc.mp h).1
  refine g.integrableOn.mono' ((arcOperator_measurable hw X W B i b).norm.pow_const
    2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact operator_point hw x _ _ _ _ ⟨hy.1.le,hy.2⟩

/-- Equation (8) for the actual, disjoint, measurable assignment on one period.
    Includes both endpoints of the list of possible numerators. -/
theorem operator8 (hw : ContDiff ℝ ∞ w) (hb : ∀ v, ‖w v‖ ≤ 1)
    (x : 1 < X) (wp : 0 < W) (B : ℝ) (i : ℕ) (b : SourcePoint → ℂ) :
    X * (∫ y in (0:ℝ)..1, ‖arcOperator hw X W B i b y‖^2) ≤
      operatorCost X W * ∑ z ∈ fullWindow X (2^i) B, ‖b z‖^2 := by
  let F := (2:ℝ)^i
  have fp : 1 ≤ F := one_le_pow₀ (by norm_num)
  have xp : 0 < X := by linarith
  let Q := maxSource X F
  let G := fun y => ∑ q ∈ Icc 1 Q, branchSum hw X W F B b q y
  have g : Integrable G :=
    integrable_finsetSum _ fun _ h => branchSum_integrable hw xp wp _ _ _ (mem_Icc.mp h).1
  have l : (∫ y in (0:ℝ)..1, ‖arcOperator hw X W B i b y‖^2) ≤ ∫ y, G y := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine le_trans ?_ (setIntegral_le_integral (s:=Set.Ioc 0 1) g
      (Eventually.of_forall fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) g.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact operator_point hw x _ _ _ _ ⟨hy.1.le,hy.2⟩
  refine (mul_le_mul_of_nonneg_left l xp.le).trans ?_
  unfold G
  rw [integral_finsetSum _ (fun q h => branchSum_integrable hw xp wp F B b
    (q:=q) (mem_Icc.mp h).1),mul_sum]
  refine (sum_le_sum (fun q h => branch_sum_bound hw hb xp wp F B b q (mem_Icc.mp h).1)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (source_average x fp B b) (by positivity :
    0 ≤ 2*(X/W * exp 16))).trans_eq ?_
  unfold operatorCost F
  ring

def belowCut (X : ℝ) (b : SourcePoint → ℂ) (z : SourcePoint) :=
  if ‖b z‖ < 1/X^2 then b z else 0

theorem operator_small (hw : ContDiff ℝ ∞ w) (hb : ∀ v, ‖w v‖ ≤ 1)
    (x : 1 < X) (lg : 1 ≤ log X) (wp : 0 < W) (bp : 0 ≤ B) (i : ℕ)
    (b : SourcePoint → ℂ) :
    X * (∫ y in (0:ℝ)..1, ‖arcOperator hw X W B i (belowCut X b) y‖^2) ≤
      operatorCost X W * (6*log X^B/X^3) := by
  have xp : 0 < X := by linarith
  refine (operator8 hw hb x wp B i (belowCut X b)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by unfold operatorCost; positivity)
  have h := small_coeff_mass x lg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)) bp b
  simpa [sum_filter,belowCut,apply_ite (fun z : ℂ => ‖z‖),ite_pow] using h

end

end GoldbachReview
end
