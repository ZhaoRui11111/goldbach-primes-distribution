import G08Sieve

/-! # 09　样本选择

用分数矩选择小集合，分离入选项、剩余项和小系数误差。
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
open scoped ArithmeticFunction.zeta

section

/-! ### FractionPower -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ V U L M : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

def quota (X : ℝ) (s : Finset ℕ) (v : ℕ → ℝ) := X^2/(∏ i ∈ s, v i)^2
def partCost (H U : ℝ) := min (H^2) (H*U)
def qualifies (s : Finset ℕ) (k : ℕ → ℕ) (v : ℕ → ℝ) (H X σ : ℝ) :=
  ∀ i ∈ s, v i^2 / lengths k i * partCost H (quota X s v) *
    quota X s v ^ (1/32:ℝ) ≤ X^(1-σ)

lemma fraction_point {x : ℝ} (xp : 0 ≤ x) (up : 0 < U) (l : 1 ≤ x^2*U) :
    x^(31/16:ℝ) ≤ U^(1/32:ℝ)*x^2 := by
  have h := one_le_rpow l (by norm_num : (0:ℝ) ≤ 1/32)
  rw [mul_rpow (sq_nonneg _) up.le,← rpow_natCast_mul xp] at h
  refine (le_mul_of_one_le_left (by positivity : 0 ≤ x^(31/16:ℝ)) h).trans_eq ?_
  rw [mul_comm (x ^ _),mul_assoc,← rpow_add_of_nonneg xp (by norm_num) (by norm_num)]
  norm_num

lemma quota_pos (xp : 0 < X) (vp : ∀ i ∈ s, 0 < v i) : 0 < quota X s v := by
  have p := prod_pos vp
  unfold quota
  positivity

/-- When U >= 1, some omitted-factor length has the required saving.
    Multiplying all trial inequalities avoids choices of real k-th roots. -/
lemma small_ratio (xp : 0 < X) (ne : s.Nonempty) (hs : s.card ≤ 10)
    (vp : ∀ i ∈ s, 0 < v i) (up : 1 ≤ quota X s v)
    (act : Active s k X η) :
    ∃ i ∈ s, v i^2 * volumeScale (s.erase i) k ^ 2 * quota X s v ^ (1/32:ℝ) ≤
      3072^2 * X^2 := by
  let P := volumeScale s k
  let T := quota X s v ^ (1/32:ℝ)
  let Y := ∏ i ∈ s, v i
  have pp : 0 < P := zero_lt_one.trans_le (volume_one _ _)
  have yp : 0 < Y := prod_pos vp
  have top : T^s.card ≤ quota X s v := by
    unfold T
    rw [← rpow_mul_natCast (zero_le_one.trans up)]
    have l : (s.card:ℝ) ≤ 10 := by exact_mod_cast hs
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le up
      (show (1/32:ℝ)*s.card ≤ 1 by linarith)
  have t₁ : Y^2*T^s.card ≤ X^2 := by
    refine (mul_le_mul_of_nonneg_left top (sq_nonneg _)).trans_eq ?_
    change Y^2*(X^2/Y^2) = _
    field_simp
  obtain ⟨m,cm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ne).ne'
  have t₂ : (P^2)^s.card*X^2 ≤ (3072^2*X^2)^s.card*P^2 := by
    have p : P^2 ≤ 3072^2 * X^2 :=
      (pow_le_pow_left₀ pp.le act.2 2).trans_eq (mul_pow ..)
    rw [cm,pow_succ (P^2) m,pow_succ (3072^2*X^2) m]
    calc
      _ ≤ (3072^2*X^2)^m*P^2*X^2 := by gcongr
      _ = (3072^2*X^2)^m*X^2*P^2 := by ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg X]
  by_contra! bad
  have lt : (∏ i ∈ s, (3072^2*X^2)*lengths k i^2) <
      ∏ i ∈ s, v i^2*P^2*T := by
    refine prod_lt_prod_of_nonempty₀ ?_ ?_ ne
    · intro i _
      unfold lengths
      positivity
    intro i hi
    have t : P = lengths k i * volumeScale (s.erase i) k := (mul_prod_erase _ _ hi).symm
    rw [t]
    have z := mul_lt_mul_of_pos_right (bad i hi) (by unfold lengths; positivity : 0 < lengths k i^2)
    unfold T
    linarith
  simp only [prod_mul_distrib,prod_const,prod_pow] at lt
  rw [← mul_pow] at lt
  change (3072^2*X^2)^s.card*P^2 < Y^2*(P^2)^s.card*T^s.card at lt
  linarith only [lt,t₂,mul_le_mul_of_nonneg_left t₁ (by positivity : 0 ≤ (P^2)^s.card)]

end

section

/-! ### GroupCost -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ V U L M : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

lemma boxLoss_pos (x : 1 < X) (B : ℝ) : 0 ≤ boxLoss X B := by
  have t := sieveConst_pos
  have h := meanLoss_nonneg x
  have p := log_pos x
  unfold boxLoss
  positivity

def groupCost (X B : ℝ) :=
  sieveConst*(2048+8*log X^B) + (65537+4*log X^B+576*boxLoss X B*log X^B*log (2*X))

lemma groupCost_pos (x : 1 < X) (B : ℝ) : 0 ≤ groupCost X B := by
  have t := sieveConst_pos
  have e := boxLoss_pos x B
  have l := log_pos x
  have g := log_nonneg (by linarith : 1 ≤ 2*X)
  unfold groupCost
  positivity

lemma group_cost_le (x : 1 < X) (fp : 1 ≤ F) (dp : 1 ≤ D) (dx : D ≤ X)
    (ju : (J:ℝ) ≤ 2*(F*log X^B)) (up : 1 ≤ U)
    (card : (W.card:ℝ) ≤ boxLoss X B*U) (mp : 1 ≤ M) (n : (N:ℝ) ≤ 2048*M) :
    jointCost N J D W ≤ groupCost X B * (M+partCost (D*F) U) := by
  have sp := sieveConst_pos
  have e := boxLoss_pos x B
  have l := log_pos x
  have g := log_nonneg (by linarith : 1 ≤ 2*X)
  have gd := log_nonneg (by linarith : 1 ≤ 2*D)
  have h := log_le_log (by linarith : 0 < 2*D)
    (show 2*D ≤ 2*X by linarith)
  let c := sieveConst*(2048+8*log X^B)
  let d := 65537+4*log X^B+576*boxLoss X B*log X^B*log (2*X)
  have cp : 0 ≤ c := by unfold c; positivity
  have pp : 0 ≤ d := by unfold d; positivity
  unfold jointCost partCost
  rcases le_total ((D*F)^2) (D*F*U) with b|b
  · rw [min_eq_left b]
    refine (min_le_left _ _).trans ?_
    have v : (2*D)^2*J ≤ 8*log X^B*(D*F)^2 := by
      calc
        _ ≤ (2*D)^2*(2*(F*log X^B)) := mul_le_mul_of_nonneg_left ju (sq_nonneg _)
        _ = (8*log X^B*D^2)*F := by ring
        _ ≤ (8*log X^B*D^2)*F^2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = _ := by ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show c ≤ groupCost X B from le_add_of_nonneg_right pp)
      (show 0 ≤ M+(D*F)^2 by positivity))
    unfold c
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ sp.le
    linarith only [n,v,show 0 ≤ 8*log X^B*M by positivity,sq_nonneg (D*F)]
  rw [min_eq_right b]
  refine (min_le_right _ _).trans ?_
  have hu : F ≤ D*F*U :=
    (le_mul_of_one_le_left (by linarith) dp).trans (le_mul_of_one_le_right (by positivity) up)
  have jl : 2*(J:ℝ) ≤ 4*log X^B*(D*F*U) := by
    linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ log X^B)]
  have t : W.card*(288*D*J*log (2*D)) ≤
      (576*boxLoss X B*log X^B*log (2*X))*(D*F*U) := by
    refine le_trans (b:=boxLoss X B*U * (288*D*(2*(F*log X^B))*log (2*X))) ?_ (by exact le_of_eq (by ring))
    gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show d ≤ groupCost X B from le_add_of_nonneg_left cp)
    (show 0 ≤ M+D*F*U by positivity))
  unfold sparseCost d
  linarith only [t,jl,n,mp,show 0 ≤ log X^B*M by positivity,
    show 0 ≤ D*F*U by positivity,show 0 ≤ boxLoss X B*log X^B*log (2*X)*M by positivity]

lemma omit_bound (xp : 1 ≤ X) (sp : 0 < σ) (act : Active s k X η)
    (ok : qualifies s k v (D*F) X σ) {i : ℕ} (hi : i ∈ s) :
    v i^2 * volumeScale (s.erase i) k * partCost (D*F) (quota X s v) *
      quota X s v ^ (1/32:ℝ) ≤ 3072 * X^2 := by
  have p := zero_le_one.trans (volume_one s k)
  have t : X^(1-σ) ≤ X := by
    simpa using rpow_le_rpow_of_exponent_le xp (show 1-σ ≤ 1 by linarith)
  refine le_trans (le_of_eq ?_) (mul_le_mul ((ok i hi).trans t) (le_refl (volumeScale s k))
    p (zero_le_one.trans xp) |>.trans ((mul_le_mul_of_nonneg_left act.2 (zero_le_one.trans xp)).trans_eq
      (by ring)))
  have np : 0 < lengths k i := by unfold lengths; positivity
  rw [show volumeScale s k = lengths k i * volumeScale (s.erase i) k from
    (mul_prod_erase _ _ hi).symm]
  field_simp

end

section

/-! ### GroupInputs -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ V U L M : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

structure GroupSetup (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X F B η : ℝ) : Prop where
  x : 8388608 ≤ X
  lg : 1 ≤ log X
  fp : 1 ≤ F
  bp : 0 ≤ B
  ne : s.Nonempty
  hs : s.card ≤ 10
  act : Active s k X η
  factors : Factors 1 s (packets c f k) (lengths k) (1+2*log X)
  mass : (∑ z ∈ fullWindow X F B, ‖sourceCoeff s k f c X z‖^2) ≤ boxLoss X B

def inBand (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (v : ℕ → ℝ) (z : SourcePoint) : Prop :=
  ∀ i ∈ s, v i ≤ ‖(packets c f k i).eval (q:=z.1.1) (Additive.ofMul z.1.2,z.2)‖ ∧
    ‖(packets c f k i).eval (q:=z.1.1) (Additive.ofMul z.1.2,z.2)‖ < 2*v i

lemma band_lower (xp : 0 < X) (vp : ∀ i ∈ s, 0 < v i)
    {z : SourcePoint} (hz : inBand s k f c v z) :
    1 ≤ ‖sourceCoeff s k f c X z‖^2 * quota X s v := by
  have p := prod_pos vp
  have t : (∏ i ∈ s, v i) ≤ ‖sourceEval s k f c z‖ := by
    rw [sourceEval,norm_prod]
    exact prod_le_prod₀ (fun i hi => (vp i hi).le) (fun i hi => (hz i hi).1)
  rw [sourceCoeff_norm xp,div_pow,quota]
  field_simp
  exact pow_le_pow_left₀ p.le t _

lemma band_upper (xp : 0 < X) {z : SourcePoint} (hz : inBand s k f c v z)
    {i : ℕ} (hi : i ∈ s) :
    ‖sourceCoeff s k f c X z‖^2 ≤ (4*v i^2/X^2)*‖sourceEval (s.erase i) k f c z‖^2 := by
  rw [sourceCoeff_norm xp,sourceEval,← mul_prod_erase _ _ hi,norm_mul]
  have h := (hz i hi).2.le
  exact (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) xp.le)
      2).trans_eq (by unfold sourceEval; ring)

lemma group_size (r : GroupSetup s k f c X F B η) (sub : W ⊆ fullWindow X F B)
    (vp : ∀ i ∈ s, 0 < v i) (hv : ∀ z ∈ W, inBand s k f c v z) :
    (W.card:ℝ) ≤ boxLoss X B * quota X s v := by
  have xp : 0 < X := by linarith [r.x]
  have p := quota_pos xp vp
  calc
    _ = ∑ _z ∈ W, (1:ℝ) := by simp
    _ ≤ ∑ z ∈ W, ‖sourceCoeff s k f c X z‖^2 * quota X s v :=
      sum_le_sum fun z hz => band_lower xp vp (hv z hz)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans r.mass) p.le

lemma group_subproduct (r : GroupSetup s k f c X F B η) (sub : W ⊆ fullWindow X F B)
    (vp : ∀ i ∈ s, 0 < v i) (hv : ∀ z ∈ W, inBand s k f c v z)
    (up : 1 ≤ quota X s v) (dx : D ≤ X) (src : SourceBox W (windowHeight X F B) D)
    {t : Finset ℕ} (ts : t ⊆ s) :
    (∑ z ∈ W, ‖sourceEval t k f c z‖^2) ≤
      groupCost X B * (volumeScale t k + partCost (D*F) (quota X s v)) *
        (2048*volumeScale t k*meanLoss X) := by
  have x := r.x
  have xp : 1 < X := by linarith
  have fp := r.fp
  have lg := r.lg
  have jp : 1 ≤ F*log X^B := one_le_mul_of_one_le_of_one_le fp (one_le_rpow lg r.bp)
  have ju : (windowHeight X F B:ℝ) ≤ 2*(F*log X^B) :=
    (Nat.ceil_lt_add_one (zero_le_one.trans jp)).le.trans (by linarith)
  have n := last_scale ((card_le_card ts).trans r.hs) k
  have card := group_size r sub vp hv
  have b := group_cost_le xp fp src.d1 dx ju up card (volume_one t k) n
  have mt : volumeScale t k ≤ volumeScale s k :=
    prod_le_prod_of_subset_of_one_le₀ ts (fun _ _ => by unfold lengths; positivity)
      (fun _ _ _ => one_le_pow₀ (by norm_num))
  have u : (lastIndex t k:ℝ) ≤ X^2 := by
    have := r.act.2
    nlinarith
  have m := divisor_loss_le _ xp ((first_pos t k).trans_le (endpoints t k)) u
  have mp := meanLoss_nonneg xp
  have d := src.d1
  have g := groupCost_pos xp B
  have pos := le_trans zero_le_one (volume_one t k)
  have c₁ : 0 ≤ partCost (D*F) (quota X s v) := by unfold partCost; positivity
  have ml : 0 ≤ divisorLoss (1+2*log X) (lastIndex t k) := by
    have := log_natCast_nonneg (lastIndex t k)
    unfold divisorLoss
    positivity
  exact (two_sieves src r.factors ts).trans (mul_le_mul b
    (mul_le_mul n m ml (by positivity)) (by positivity) (by positivity))

end

section

/-! ### FractionGroup -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ V U L M : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

def groupLoss (X B : ℝ) := boxLoss X B +
    8192 * groupCost X B * meanLoss X * (3072^2+3072)

lemma groupLoss_pos (x : 1 < X) (B : ℝ) : 0 ≤ groupLoss X B := by
  have := boxLoss_pos x B
  have := groupCost_pos x B
  have := meanLoss_nonneg x
  unfold groupLoss
  positivity

lemma combine_cost {T V P G E : ℝ} (xp : 0 < X) (gp : 0 ≤ G) (ep : 0 ≤ E)
    (small : V^2*M^2*T ≤ 3072^2*X^2) (other : V^2*M*P*T ≤ 3072*X^2) :
    T*((4*V^2/X^2)*(G*(M+P)*(2048*M*E))) ≤ 8192*G*E*(3072^2+3072) := by
  calc
    _ = 8192*G*E*((V^2*M^2*T+V^2*M*P*T)/X^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by positivity)

theorem group_fraction (r : GroupSetup s k f c X F B η) (sub : W ⊆ fullWindow X F B)
    (vp : ∀ i ∈ s, 0 < v i) (hv : ∀ z ∈ W, inBand s k f c v z)
    (dx : D ≤ X) (src : SourceBox W (windowHeight X F B) D)
    (ok : qualifies s k v (D*F) X σ) (sp : 0 < σ) :
    (∑ z ∈ W, ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) ≤ groupLoss X B := by
  have x : 1 < X := by linarith [r.x]
  have xp : 0 < X := by linarith
  have p := quota_pos xp vp
  let T := quota X s v ^ (1/32:ℝ)
  have tp : 0 ≤ T := by unfold T; positivity
  have m : (∑ z ∈ W, ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) ≤
      T*∑ z ∈ W, ‖sourceCoeff s k f c X z‖^2 := by
    rw [mul_sum]
    exact sum_le_sum fun z hz => fraction_point (norm_nonneg _) p (band_lower xp vp (hv z hz))
  have g := groupCost_pos x B
  have e := meanLoss_nonneg x
  have c₁ := boxLoss_pos x B
  rcases le_total (quota X s v) 1 with lo|up
  · have l : T ≤ 1 := rpow_le_one p.le lo (by norm_num)
    refine m.trans ((mul_le_of_le_one_left (by positivity) l).trans ?_)
    exact ((sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans r.mass).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨i,hi,small⟩ := small_ratio xp r.ne r.hs vp up r.act
  have b := group_subproduct r sub vp hv up dx src (erase_subset i s)
  have mass : (∑ z ∈ W, ‖sourceCoeff s k f c X z‖^2) ≤
      (4*v i^2/X^2)*(∑ z ∈ W, ‖sourceEval (s.erase i) k f c z‖^2) := by
    rw [mul_sum]
    exact sum_le_sum fun z hz => band_upper xp (hv z hz) hi
  have total := mass.trans (mul_le_mul_of_nonneg_left b (by positivity))
  exact (m.trans (mul_le_mul_of_nonneg_left total tp)).trans
    ((combine_cost xp g e small (omit_bound x.le sp r.act ok hi)).trans
      (le_add_of_nonneg_left c₁))

lemma qualifies_mono {h H σ : ℝ} (le : h ≤ H) (hp : 0 ≤ h) (p : 0 < quota X s v)
    (big : qualifies s k v H X σ) : qualifies s k v h X σ := by
  intro i hi
  refine le_trans ?_ (big i hi)
  unfold partCost lengths
  gcongr

end

section

/-! ### SelectedGroups -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ θ ν δ K : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

abbrev Cell (s : Finset ℕ) := ℕ × Indices s
def cells (s : Finset ℕ) (X : ℝ) := range (depth X+1) ×ˢ indexSet s (lastLevel X)

def inCell (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X F σ : ℝ) (u : Cell s) (z : SourcePoint) : Prop :=
  let D := (2:ℝ)^u.1
  let V := threshold X u.2
  D ≤ X ∧ D ≤ z.1.1 ∧ (z.1.1:ℝ) ≤ 2*D ∧
    inBand s k f c V z ∧ qualifies s k V (z.1.1*F) X σ

def chosen (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X F B σ : ℝ) :=
  (fullWindow X F B).filter fun z => ∃ u ∈ cells s X, inCell s k f c X F σ u z

def cellCount (X : ℝ) := 8*(1+log X) * (300*(1+log X))^10

lemma cells_le (hs : s.card ≤ 10) (xp : 1 < X) :
    ((cells s X).card:ℝ) ≤ cellCount X := by
  rw [cells,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul (depth_bound xp) (layer_count hs xp) (Nat.cast_nonneg _)
    (by linarith [log_pos xp])

set_option maxRecDepth 4000 in
lemma cell_moment (r : GroupSetup s k f c X F B η) (sp : 0 < σ) (u : Cell s) :
    (∑ z ∈ fullWindow X F B with inCell s k f c X F σ u z,
      ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) ≤ groupLoss X B := by
  let W := (fullWindow X F B).filter (inCell s k f c X F σ u)
  let D := (2:ℝ)^u.1
  let v := threshold X u.2
  have x : 1 < X := by linarith [r.x]
  have xp : 0 < X := by linarith
  have vp : ∀ i ∈ s, 0 < v i := by
    intro i _
    unfold v threshold levelBase
    positivity
  have dp : 1 ≤ D := one_le_pow₀ (by norm_num)
  have fp := r.fp
  have src : SourceBox W (windowHeight X F B) D := by
    refine ⟨dp,(source_height x r.lg fp r.bp).1,?_,?_⟩
    · intro z hz
      obtain ⟨m,t⟩ := mem_filter.mp hz
      obtain ⟨h,a,_⟩ := conductor_mem.mp m
      exact ⟨h.1,t.2.2.1,a⟩
    · intro z hz
      have h := (conductor_mem.mp (mem_filter.mp hz).1).2.2
      apply _root_.abs_le.mpr
      exact_mod_cast h
  rcases W.eq_empty_or_nonempty with e|⟨z,hz⟩
  · change (∑ z ∈ W, ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) ≤ _
    rw [e,sum_empty]
    exact groupLoss_pos x B
  have w := (mem_filter.mp hz).2
  have hv : ∀ y ∈ W, inBand s k f c v y := by
    intro y hy
    have m : inCell s k f c X F σ u y := (mem_filter.mp hy).2
    exact m.2.2.2.1
  have l : D*F ≤ (z.1.1:ℝ)*F := mul_le_mul_of_nonneg_right w.2.1 (by linarith)
  have ok : qualifies s k v (D*F) X σ :=
    qualifies_mono (k:=k) (v:=v) (s:=s) (X:=X) l (by positivity) (quota_pos xp vp) w.2.2.2.2
  exact group_fraction (W:=W) r (filter_subset _ _) vp hv w.1 src ok sp

lemma cover_by_predicates {α β : Type*} (I : Finset α) (S : Finset β) (p : α → β → Prop)
    (g : β → ℝ) (gp : ∀ z, 0 ≤ g z) :
    (∑ z ∈ S with ∃ i ∈ I, p i z, g z) ≤
      ∑ i ∈ I, ∑ z ∈ S with p i z, g z := by
  simp only [sum_filter]
  rw [sum_comm (s:=I)]
  refine sum_le_sum fun z _ => ?_
  split
  · rename_i h
    obtain ⟨i,hi,t⟩ := h
    have l := single_le_sum (f:=fun j => if p j z then g z else 0)
      (fun j _ => by split <;> simp [gp]) hi
    simpa only [ite_eq_left t] using l
  · exact sum_nonneg fun i _ => by split <;> simp [gp]

theorem selected_moment (r : GroupSetup s k f c X F B η) (sp : 0 < σ) :
    (∑ z ∈ chosen s k f c X F B σ, ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) ≤
      cellCount X * groupLoss X B := by
  have x : 1 < X := by linarith [r.x]
  refine (cover_by_predicates (cells s X) (fullWindow X F B) (inCell s k f c X F σ)
    (fun z => ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) (fun _ => by positivity)).trans ?_
  refine (sum_le_sum (fun u _ => cell_moment r sp u)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (cells_le r.hs x) (groupLoss_pos x B)

end

section

/-! ### SelectionTransfer -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ θ ν δ K : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

variable {q : ℕ} [NeZero q] {hc : ContDiff ℝ ∞ c.g}

def toSource (z : Sample q) : SourcePoint := (⟨q,ch z⟩,z.2)

omit [NeZero q] in
lemma toSource_coeff (z : Sample q) :
    sourceCoeff s k f c X (toSource z) = boxCoeff s k f c X z := rfl

lemma dyadic_conductor (x : 1 < X) (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) :
    let d := Nat.log 2 q
    d ∈ range (depth X+1) ∧ (2:ℝ)^d ≤ X ∧ (2:ℝ)^d ≤ q ∧ (q:ℝ) ≤ 2*(2:ℝ)^d := by
  let d := Nat.log 2 q
  have t : (q:ℝ) ≤ X := calc
    (q:ℝ) ≤ q*F := le_mul_of_one_le_right (by positivity) fp
    _ ≤ X^(1/2:ℝ) := big
    _ ≤ X := rpow_le_self_of_one_le x.le (by norm_num)
  have l : (2:ℝ)^d ≤ q := by exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne q)
  refine ⟨mem_range.mpr ?_,l.trans t,l,?_⟩
  · have h : q ≤ ⌊3*X⌋₊ := Nat.le_floor (by linarith)
    have g := Nat.log_mono_right (b:=2) h
    unfold depth
    omega
  · have u := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
    rw [pow_succ,mul_comm] at u
    exact_mod_cast u.le

lemma source_mem (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    {z : Sample q} (m : z ∈ significant q (windowHeight X F B) s k f c X) :
    toSource z ∈ fullWindow X F B := by
  obtain ⟨h,p,_⟩ := significant_iff.mp m
  have l : q ≤ maxSource X F := Nat.le_floor ((le_div_iff₀ (by linarith : 0 < F)).mpr big)
  exact conductor_mem.mpr ⟨⟨show 1 ≤ q from NeZero.one_le,l⟩,p,h⟩

set_option maxRecDepth 4000 in
theorem BoxOutcome.transfer (r : BoxOutcome q (windowHeight X F B) s k f hc X
    (q*F) δ θ ν σ K) (x : 1 < X) (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    (u : Indices s) (ok : qualifies s k (threshold X u) (q*F) X σ)
    {z : Sample q} (hz : z ∈ sampleLayer q (windowHeight X F B) s k f hc X u) :
    toSource z ∈ chosen s k f c X F B σ := by
  obtain ⟨m,e⟩ := mem_filter.mp hz
  have h := r.cover z m
  rw [e] at h
  obtain ⟨p,t,_⟩ := r.layers u ⟨z,hz⟩
  obtain ⟨d,l,a,b⟩ := dyadic_conductor x fp big
  refine mem_filter.mpr ⟨source_mem fp big (mem_filter.mp m).1,
    ⟨(Nat.log 2 q,u),mem_product.mpr ⟨d,h⟩,l,a,b,?_,ok⟩⟩
  intro i hi
  exact ⟨p.large i hi z hz,t z hz i hi⟩

theorem BoxOutcome.remainder (r : BoxOutcome q J s k f hc X (q*F) δ θ ν σ K)
    (u : Indices s) (bad : ¬ qualifies s k (threshold X u) (q*F) X σ)
    (ne : (sampleLayer q J s k f hc X u).Nonempty) :
    radius (sampleLayer q J s k f hc X u)^2 / (q*F * quota X s (threshold X u)) ≤
      X^(-(ν+θ)/2) :=
  (r.layers u ne).2.2.resolve_right bad

end

section

/-! ### PickedSamples -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ θ ν δ K : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

variable {q : ℕ} [NeZero q] {hc : ContDiff ℝ ∞ c.g}

def takes (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F σ : ℝ) (z : Sample q) :=
  Dominated s k f hc z ∨ qualifies s k (threshold X (keyOf s k f c X z)) (q*F) X σ

def picked (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B σ : ℝ) :=
  (fullWindow X F B).filter fun z =>
    1/X^2 ≤ ‖sourceCoeff s k f c X z‖ ∧
    ∃ _inst : NeZero z.1.1, takes (q:=z.1.1) s k f hc X F σ (Additive.ofMul z.1.2,z.2)

lemma picked_iff (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    {z : Sample q} (m : z ∈ significant q (windowHeight X F B) s k f c X) :
    toSource z ∈ picked s k f hc X F B σ ↔ takes s k f hc X F σ z := by
  refine ⟨fun p => ?_,fun p => mem_filter.mpr ⟨source_mem fp big m,
    (significant_iff.mp m).2.2,⟨show NeZero q from inferInstance,p⟩⟩⟩
  obtain ⟨i,t⟩ := (mem_filter.mp p).2.2
  exact t

lemma layer_iff (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) {u : Indices s}
    {z : Sample q} (m : z ∈ sampleLayer q (windowHeight X F B) s k f hc X u) :
    toSource z ∈ picked s k f hc X F B σ ↔ qualifies s k (threshold X u) (q*F) X σ := by
  obtain ⟨h,e⟩ := mem_filter.mp m
  obtain ⟨a,b⟩ := mem_filter.mp h
  rw [picked_iff fp big a,takes,or_iff_right b,e]

def leftKeys (s : Finset ℕ) (k : ℕ → ℕ) (X h σ : ℝ) :=
  (indexSet s (lastLevel X)).filter fun u => ¬ qualifies s k (threshold X u) h X σ

set_option maxRecDepth 4000 in
theorem BoxOutcome.split_picked (r : BoxOutcome q (windowHeight X F B) s k f hc X
    (q*F) δ θ ν σ K) (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ))
    {T : Type*} [AddCommMonoid T] (g : Sample q → T) :
    (∑ z ∈ significant q (windowHeight X F B) s k f c X, g z) =
    (∑ z ∈ significant q (windowHeight X F B) s k f c X
      with toSource z ∈ picked s k f hc X F B σ, g z) +
    ∑ u ∈ leftKeys s k X (q*F) σ,
      ∑ z ∈ sampleLayer q (windowHeight X F B) s k f hc X u, g z := by
  let p := fun z : Sample q => toSource z ∈ picked s k f hc X F B σ
  let S := significant q (windowHeight X F B) s k f c X
  refine (sum_filter_add_sum_filter_not S p g).symm.trans (congrArg (_ + ·) ?_)
  rw [sum_filter,r.sum_split]
  have e : (∑ z ∈ exceptions s k f hc S, if ¬p z then g z else 0) = 0 := by
    refine sum_eq_zero fun z hz => ite_eq_right ?_
    obtain ⟨m,d⟩ := mem_filter.mp hz
    exact not_not.mpr ((picked_iff fp big m).mpr (Or.inl d))
  rw [e,zero_add,leftKeys,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [ite_sum_zero]
  exact sum_congr rfl fun z hz => by
    have h : p z ↔ qualifies s k (threshold X u) (q*F) X σ := layer_iff fp big hz
    simp only [h]

end

section

/-! ### PickedMoment -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ θ ν δ K : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

variable {q : ℕ} [NeZero q] {hc : ContDiff ℝ ∞ c.g}

def AllSources (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B δ θ ν σ K : ℝ) : Prop :=
  ∀ {q : ℕ} [NeZero q], (q:ℝ)*F ≤ X^(1/2:ℝ) →
    BoxOutcome q (windowHeight X F B) s k f hc X (q*F) δ θ ν σ K

def extras (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B : ℝ) :=
  (exceptions s k f hc (significant 1 (windowHeight X F B) s k f c X)).image toSource

omit [NeZero q] in
lemma from_window (x : 1 < X) (fp : 1 ≤ F) (m : q ≤ maxSource X F) :
    (q:ℝ)*F ≤ X^(1/2:ℝ) := by
  have y : 0 < F := by linarith
  have a : 0 < X := by linarith
  exact (le_div_iff₀ y).mp ((Nat.le_floor_iff (by positivity)).mp m)

set_option maxRecDepth 4000 in
lemma AllSources.include_picked (h : AllSources s k f hc X F B δ θ ν σ K)
    (x : 1 < X) (fp : 1 ≤ F) :
    picked s k f hc X F B σ ⊆ chosen s k f c X F B σ ∪ extras s k f hc X F B := by
  rintro ⟨⟨q,χ⟩,j⟩ m
  obtain ⟨w,l,i,t⟩ := mem_filter.mp m
  let inst : NeZero q := i
  let z : Sample q := (Additive.ofMul χ,j)
  obtain ⟨⟨_,b⟩,p,a⟩ := conductor_mem.mp w
  have big := from_window (q:=q) x fp b
  have r := h big
  have mz : z ∈ significant q (windowHeight X F B) s k f c X :=
    significant_iff.mpr ⟨a,p,l⟩
  change takes s k f hc X F σ z at t
  change toSource z ∈ _
  by_cases d : Dominated s k f hc z
  · have e : z ∈ exceptions s k f hc (significant q (windowHeight X F B) s k f c X) :=
      mem_filter.mpr ⟨mz,d⟩
    have one := (r.special z e).1
    subst q
    exact mem_union_right _ (mem_image_of_mem toSource e)
  · exact mem_union_left _ (r.transfer x fp big _ (t.resolve_left d)
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mz,d⟩,rfl⟩))

def pickLoss (X B K : ℝ) :=
  cellCount X * groupLoss X B + boxCost (logScale K X)^(31/16:ℝ) * heightCost

theorem picked_moment (h : AllSources s k f hc X F B δ θ ν σ K)
    (r : GroupSetup s k f c X F B η) (sp : 0 < σ) (fm : F ≤ X^(1/2:ℝ)) :
    (∑ z ∈ picked s k f hc X F B σ, ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) ≤
      pickLoss X B K := by
  have x : 1 < X := by linarith [r.x]
  let g := fun z => ‖sourceCoeff s k f c X z‖^(31/16:ℝ)
  let E := extras s k f hc X F B
  let A := chosen s k f c X F B σ
  have ge : ∀ z, 0 ≤ g z := fun _ => by unfold g; positivity
  have o := h (q:=1) (by simpa using fm)
  have t : (∑ z ∈ E, g z) ≤ boxCost (logScale K X)^(31/16:ℝ) * heightCost :=
    (sum_image_le_of_nonneg (fun z _ => ge z)).trans o.exceptional
  refine (sum_le_sum_of_subset_of_nonneg (h.include_picked x r.fp) (fun z _ _ => ge z)).trans ?_
  refine (le_add_of_nonneg_right (sum_nonneg (s:=A ∩ E) (f:=g) (fun z _ => ge z))).trans ?_
  rw [sum_union_inter]
  exact add_le_add (selected_moment r sp) t

end

section

/-! ### LogBounds -/

def LogBound (f : ℝ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
  0 ≤ f X ∧ f X ≤ log X ^ C

variable {f g : ℝ → ℝ}

lemma LogBound.const {a : ℝ} (ha : 0 ≤ a) : LogBound (fun _ => a) := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop a)] with X x
  exact ⟨ha,by simpa using x⟩

lemma LogBound.lg : LogBound log := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [eventually_ge_atTop 1] with X x
  exact ⟨log_nonneg x,by simp⟩

lemma LogBound.twice : LogBound (fun X => log (2*X)) := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
    with X x y
  refine ⟨log_nonneg (by linarith),?_⟩
  rw [log_mul (by norm_num) (by linarith),rpow_two]
  nlinarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

lemma LogBound.add (a : LogBound f) (b : LogBound g) :
    LogBound (fun X => f X + g X) := by
  obtain ⟨A,ap,u⟩ := a
  obtain ⟨B,bp,v⟩ := b
  refine ⟨A+B+1,by positivity,?_⟩
  filter_upwards [u,v,tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with X h t x
  have l : 1 ≤ log X := by linarith
  have p : 0 < log X := by linarith
  refine ⟨add_nonneg h.1 t.1,?_⟩
  rw [rpow_add p,rpow_one]
  have m := h.2.trans (rpow_le_rpow_of_exponent_le l (le_add_of_nonneg_right bp))
  have n := t.2.trans (rpow_le_rpow_of_exponent_le l (le_add_of_nonneg_left ap))
  exact (add_le_add m n).trans ((mul_two _).symm.le.trans
    (mul_le_mul_of_nonneg_left x (by positivity)))

lemma LogBound.mul (a : LogBound f) (b : LogBound g) :
    LogBound (fun X => f X * g X) := by
  obtain ⟨A,ap,u⟩ := a
  obtain ⟨B,bp,v⟩ := b
  refine ⟨A+B,add_nonneg ap bp,?_⟩
  filter_upwards [u,v,eventually_gt_atTop 1] with X h t x
  rw [rpow_add (log_pos x)]
  exact ⟨mul_nonneg h.1 t.1,mul_le_mul h.2 t.2 t.1 (h.1.trans h.2)⟩

lemma LogBound.rpow (a : LogBound f) {p : ℝ} (hp : 0 ≤ p) :
    LogBound (fun X => f X ^ p) := by
  obtain ⟨A,ap,u⟩ := a
  refine ⟨A*p,mul_nonneg ap hp,?_⟩
  filter_upwards [u,eventually_ge_atTop 1] with X h x
  rw [Real.rpow_mul (log_nonneg x)]
  exact ⟨Real.rpow_nonneg h.1 _,Real.rpow_le_rpow h.1 h.2 hp⟩

lemma LogBound.pow (a : LogBound f) (n : ℕ) : LogBound (fun X => f X ^ n) := by
  simpa only [Real.rpow_natCast] using a.rpow (Nat.cast_nonneg n)

end

section
variable {B K : ℝ}

/-! ### SelectionLoss -/

lemma meanLoss_bound : LogBound meanLoss := by
  have t := (LogBound.const zero_le_one).add
    ((LogBound.const (by norm_num : (0:ℝ) ≤ 2)).mul LogBound.lg)
  exact (t.pow 20).mul (t.pow (2^20-1))

lemma boxLoss_bound (bp : 0 ≤ B) : LogBound (fun X => boxLoss X B) := by
  have a := LogBound.const (by norm_num : (0:ℝ) ≤ 8388608)
  have b := (LogBound.const (by norm_num : (0:ℝ) ≤ 2)).mul (LogBound.lg.rpow bp)
  exact (((LogBound.const sieveConst_pos.le).mul (a.add b)).mul a).mul meanLoss_bound

lemma groupCost_bound (bp : 0 ≤ B) : LogBound (fun X => groupCost X B) := by
  have l := LogBound.lg.rpow bp
  have a := (LogBound.const sieveConst_pos.le).mul
    ((LogBound.const (by norm_num : (0:ℝ) ≤ 2048)).add
      ((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l))
  have b := (LogBound.const (by norm_num : (0:ℝ) ≤ 65537)).add
    ((LogBound.const (by norm_num : (0:ℝ) ≤ 4)).mul l)
  have d := (((LogBound.const (by norm_num : (0:ℝ) ≤ 576)).mul
    (boxLoss_bound bp)).mul l).mul LogBound.twice
  exact a.add (b.add d)

lemma groupLoss_bound (bp : 0 ≤ B) : LogBound (fun X => groupLoss X B) := by
  have t := ((LogBound.const (by norm_num : (0:ℝ) ≤ 8192)).mul
    (groupCost_bound bp)).mul meanLoss_bound
  exact (boxLoss_bound bp).add (t.mul (LogBound.const
    (by norm_num : (0:ℝ) ≤ 3072^2+3072)))

lemma pickLoss_bound (bp : 0 ≤ B) (kp : 1 ≤ K) : LogBound (fun X => pickLoss X B K) := by
  have l := (LogBound.const zero_le_one).add LogBound.lg
  have n : LogBound cellCount := ((LogBound.const (by norm_num : (0:ℝ) ≤ 8)).mul l).mul
    (((LogBound.const (by norm_num : (0:ℝ) ≤ 300)).mul l).pow 10)
  have a := ((LogBound.const (zero_le_one.trans kp)).mul l).pow 4
  have b := (((LogBound.const (by norm_num : (0:ℝ) ≤ 2)).mul (a.pow 10)).pow 10).mul a
  have e := (b.rpow (by norm_num : (0:ℝ) ≤ 31/16)).mul
    (LogBound.const (zero_le_one.trans heightCost_one))
  exact (n.mul (groupLoss_bound bp)).add e

end

section

/-! ### LayerCost -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ θ ν δ K : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

variable {q : ℕ} [NeZero q] {hc : ContDiff ℝ ∞ c.g}

def remainderCost (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (q J : ℕ) [NeZero q] (X F σ : ℝ) (u : Indices s) :=
  let W := sampleLayer q J s k f hc X u
  let U := quota X s (threshold X u)
  if u ∈ leftKeys s k X (q*F) σ then
    (W.card:ℝ)/U * (radius W^2/(q*F*U)) else 0

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
lemma BoxOutcome.layer_cost (r : BoxOutcome q J s k f hc X (q*F) δ θ ν σ K)
    (x : 0 < X) (u : Indices s) :
    remainderCost s k f hc q J X F σ u ≤
    (∑ z ∈ sampleLayer q J s k f hc X u, ‖boxCoeff s k f c X z‖^2) *
      X^(-(ν+θ)/2) := by
  let W := sampleLayer q J s k f hc X u
  let U := quota X s (threshold X u)
  unfold remainderCost
  dsimp only
  split
  case isFalse => positivity
  rename_i a
  rcases W.eq_empty_or_nonempty with e|ne
  · simp only [show sampleLayer q J s k f hc X u = ∅ from e,
      card_empty,Nat.cast_zero,zero_div,zero_mul,sum_empty,le_refl]
  obtain ⟨p,t,_⟩ := r.layers u ne
  have up : 0 < U := quota_pos x p.vpos
  have l : (W.card:ℝ)/U ≤ ∑ z ∈ W, ‖boxCoeff s k f c X z‖^2 := by
    rw [div_le_iff₀ up,sum_mul]
    have aux (z : Sample q) (hz : z ∈ W) : 1 ≤ ‖boxCoeff s k f c X z‖^2 * U := by
      have b : inBand s k f c (threshold X u) (toSource z) :=
        fun i hi => ⟨p.large i hi z hz,t z hz i hi⟩
      have m := band_lower (z:=toSource z) (k:=k) (f:=f) (c:=c) x p.vpos b
      rw [toSource_coeff] at m
      exact m
    have m := sum_le_sum aux
    rw [sum_const,nsmul_eq_mul,mul_one] at m
    exact m
  exact (mul_le_mul_of_nonneg_left (r.remainder u (mem_filter.mp a).2 ne)
    (div_nonneg (Nat.cast_nonneg _) up.le)).trans
      (mul_le_mul_of_nonneg_right l (by positivity))

theorem BoxOutcome.conductor_cost (r : BoxOutcome q J s k f hc X (q*F) δ θ ν σ K)
    (x : 0 < X) :
    (∑ u ∈ indexSet s (lastLevel X), remainderCost s k f hc q J X F σ u) ≤
    (∑ z ∈ significant q J s k f c X, ‖boxCoeff s k f c X z‖^2) *
      X^(-(ν+θ)/2) := by
  refine (sum_le_sum (fun u _ => r.layer_cost x u)).trans ?_
  rw [← sum_mul,r.sum_split]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

lemma toSource_injective (q : ℕ) : Function.Injective (toSource (q:=q)) := by
  rintro ⟨χ,j⟩ ⟨ψ,k⟩ h
  simp [toSource,ch] at h
  exact Prod.ext (congrArg Additive.ofMul h.1) h.2

lemma mass_slice (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) :
    (∑ z ∈ significant q (windowHeight X F B) s k f c X, ‖boxCoeff s k f c X z‖^2) ≤
    ∑ z ∈ fullWindow X F B with z.1.1 = q, ‖sourceCoeff s k f c X z‖^2 := by
  let S := significant q (windowHeight X F B) s k f c X
  have l : S.image toSource ⊆ (fullWindow X F B).filter (fun z => z.1.1 = q) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨source_mem fp big hz,rfl⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg l (by intros; positivity))
  rw [sum_image (toSource_injective q).injOn]
  exact le_rfl

end

section

/-! ### TotalCost -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ θ ν δ K : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

variable {q : ℕ} [NeZero q] {hc : ContDiff ℝ ∞ c.g}

def energyCost (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B σ : ℝ) :=
  ∑ i ∈ range (maxSource X F), ∑ u ∈ indexSet s (lastLevel X),
    remainderCost s k f hc (i+1) (windowHeight X F B) X F σ u

lemma split_window (X F B : ℝ) (g : SourcePoint → ℝ) :
    (∑ i ∈ range (maxSource X F), ∑ z ∈ fullWindow X F B with z.1.1 = i+1, g z) =
      ∑ z ∈ fullWindow X F B, g z := by
  let a := fun z : SourcePoint => z.1.1-1
  have h : ∀ z ∈ fullWindow X F B, a z ∈ range (maxSource X F) := by
    intro z hz
    have t := (conductor_mem.mp hz).1
    unfold a
    exact mem_range.mpr (by omega)
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to h g)
  refine sum_congr rfl fun i _ => sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [mem_filter,a]
  by_cases m : z ∈ fullWindow X F B
  · have p := (conductor_mem.mp m).1.1
    simp only [m,true_and]
    omega
  · simp [m]

theorem total_energyCost (h : AllSources s k f hc X F B δ θ ν σ K)
    (r : GroupSetup s k f c X F B η) :
    energyCost s k f hc X F B σ ≤ boxLoss X B * X^(-(ν+θ)/2) := by
  have x : 1 < X := by linarith [r.x]
  have p : 0 < X := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r.mass (by positivity : 0 ≤ X^(-(ν+θ)/2)))
  rw [← split_window,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have b := from_window (q:=i+1) x r.fp (mem_range.mp hi)
  exact ((h b).conductor_cost p).trans
    (mul_le_mul_of_nonneg_right (mass_slice r.fp b) (by positivity))

end

section
variable {ι : Type*} {W : Finset ι} {d u : ι → ℂ} {C M U : ℝ}

/-! ### DualTest -/

lemma dual_exponent (col : ∀ z ∈ W, ‖u z‖^2 ≤ M) (mp : 0 ≤ M)
    (mass : (∑ z ∈ W, ‖u z‖^2) ≤ U) :
    (∑ z ∈ W, ‖u z‖^(31/15:ℝ)) ≤ U*M^(1/30:ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ M^(1/30:ℝ)))
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (sq_nonneg _) (col z hz) (by norm_num : (0:ℝ) ≤ 1/30)) (sq_nonneg _))
  rw [← rpow_natCast_mul (norm_nonneg _),← rpow_natCast (‖u z‖) 2,
    ← rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
  norm_num

/-- Finite dual estimate with the two operator bounds in squared form. -/
theorem dual_test (moment : (∑ z ∈ W, ‖d z‖^(31/16:ℝ)) ≤ C)
    (mass : (∑ z ∈ W, ‖u z‖^2) ≤ U) (col : ∀ z ∈ W, ‖u z‖^2 ≤ M) (mp : 0 ≤ M) :
    ‖∑ z ∈ W, d z * u z‖^2 ≤ C^(32/31:ℝ) * U^(30/31:ℝ) * M^(1/31:ℝ) := by
  have cp : 0 ≤ C := le_trans (by positivity) moment
  have up : 0 ≤ U := le_trans (by positivity) mass
  have pq : HolderConjugate (31/16:ℝ) (31/15) := holderConjugate_iff.mpr (by norm_num)
  have h := inner_le_Lp_mul_Lq_of_nonneg (f:=fun z => ‖d z‖) (g:=fun z => ‖u z‖) W pq
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  have n := norm_sum_le W (fun z => d z*u z)
  simp only [norm_mul] at n
  have t := (n.trans h).trans (mul_le_mul
    (rpow_le_rpow (by positivity) moment (by norm_num))
    (rpow_le_rpow (by positivity) (dual_exponent col mp mass) (by norm_num))
    (by positivity) (by positivity))
  refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans_eq ?_
  rw [mul_pow,← rpow_mul_natCast cp,← rpow_mul_natCast (by positivity : 0 ≤ U*M^(1/30:ℝ)),
    mul_rpow up (by positivity),← rpow_mul mp,← mul_assoc]
  norm_num

end

section

/-! ### BoxSelection -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ θ ν δ K : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

variable {q : ℕ} [NeZero q] {hc : ContDiff ℝ ∞ c.g}

lemma effective_setup (bp : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∀ {F : ℝ}, 1 ≤ F → ∀ (η : ℝ) {r : ℕ}, r < 5 →
    ∀ u ∈ activeSet (slots r) (depth X) X η,
      GroupSetup (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff X F B η := by
  filter_upwards [eventuallyAllowance (δ:=1/2) (by norm_num) le_rfl,
    eventually_ge_atTop 8388608,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X a x lg
  intro F fp η r hr u hu
  have hs := slots_small hr
  have act := (mem_filter.mp hu).2
  have xp : 0 < X := by linarith
  have ax : X^(1/2:ℝ) ≤ X := by linarith [a.budget,a.big]
  have kind : ∀ i ∈ slots r, InputKind (muCut X) (ingredients (muCut X) r i) :=
    fun _ _ => ingredients_kind _ _ _
  refine ⟨x,lg,fp,bp,⟨0,mem_range.mpr (by omega)⟩,hs,act,?_,
    box_mean_square hs act a.logsOnly ax x lg fp bp kind standardCutoff⟩
  exact inputFactors (k:=extendIndex u) 1 standardCutoff a.logsOnly hs kind
    (fun _ hi => box_lengths a.logsOnly ax
      (act.2.trans (mul_le_mul_of_nonneg_right (by linarith [a.big]) xp.le)) hi)

structure BoxSelection (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (hc : ContDiff ℝ ∞ c.g) (X F B δ θ ν σ K C : ℝ) : Prop where
  sources : AllSources s k f hc X F B δ θ ν σ K
  moment : (∑ z ∈ picked s k f hc X F B σ, ‖sourceCoeff s k f c X z‖^(31/16:ℝ)) ≤ log X^C
  rest : ∀ {q : ℕ} [NeZero q], (q:ℝ)*F ≤ X^(1/2:ℝ) →
    ∀ u ∈ leftKeys s k X (q*F) σ,
      (sampleLayer q (windowHeight X F B) s k f hc X u).Nonempty →
        radius (sampleLayer q (windowHeight X F B) s k f hc X u)^2 /
          (q*F*quota X s (threshold X u)) ≤ X^(-(ν+θ)/2)
  total : energyCost s k f hc X F B σ ≤ log X^C * X^(-(ν+θ)/2)

variable {C : ℝ}

def SelectedBoxes (B X δ θ ν σ K C : ℝ) : Prop :=
  ∀ {F : ℝ}, 1 ≤ F → F ≤ X^(1/2:ℝ) → ∀ (η : ℝ) {r : ℕ}, r < 5 →
    ∀ u ∈ activeSet (slots r) (depth X) X η,
      BoxSelection (slots r) (extendIndex u) (ingredients (muCut X) r)
        standardCutoff_smooth X F B δ θ ν σ K C

set_option maxRecDepth 4000 in
theorem selectedBoxes_of_actual (bp : 0 ≤ B) (sp : 0 < σ) (kp : 1 ≤ K)
    (h : ∀ᶠ X in atTop, ActualLayers B X δ θ ν σ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X in atTop, SelectedBoxes B X δ θ ν σ K C := by
  obtain ⟨C,cp,t⟩ := (pickLoss_bound bp kp).add (boxLoss_bound bp)
  refine ⟨C,cp,?_⟩
  filter_upwards [effective_setup bp,h,t,eventually_gt_atTop 1] with X a v l x
  intro F fp fm η r hr u hu
  have g := a fp η hr u hu
  have b : AllSources (slots r) (extendIndex u) (ingredients (muCut X) r)
      standardCutoff_smooth X F B δ θ ν σ K :=
    fun {_} [_] big => (v fp big η hr).2 u hu
  have pl : 0 ≤ pickLoss X B K := le_trans (by positivity) (picked_moment b g sp fm)
  have ll : pickLoss X B K + boxLoss X B ≤ log X^C := l.2
  refine ⟨b,(picked_moment b g sp fm).trans
    ((le_add_of_nonneg_right (boxLoss_pos x B)).trans ll),?_,?_⟩
  · intro q inst big i hi ne
    exact (b big).remainder i (mem_filter.mp hi).2 ne
  · have xp : 0 < X := by linarith
    exact (total_energyCost b g).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left pl).trans ll) (by positivity))

theorem improvedSelection (bp : 0 ≤ B) (t : θ < 1/2) :
    ∃ ν δ σ K C : ℝ, max θ (2/5) < ν ∧ ν < 1/2 ∧ θ < (ν+θ)/2 ∧
      0 < δ ∧ 0 < σ ∧ σ = min (3/64) (1-2*ν)/2 ∧ 1 ≤ K ∧ 0 ≤ C ∧
      ∀ᶠ X in atTop, SelectedBoxes B X δ θ ν σ K C := by
  obtain ⟨ν,δ,σ,K,u,n,dp,sp,e,kp,h⟩ := improvedActual bp t
  obtain ⟨C,cp,v⟩ := selectedBoxes_of_actual bp sp kp h
  exact ⟨ν,δ,σ,K,C,u,n,by linarith [(max_lt_iff.mp u).1],dp,sp,e,kp,cp,v⟩

end

section

/-! ### WindowSplit -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η F B D A σ θ ν δ K : ℝ} {J N : ℕ}
  {v : ℕ → ℝ} {W : Finset SourcePoint}

variable {q : ℕ} [NeZero q] {hc : ContDiff ℝ ∞ c.g}

def kept (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X F B : ℝ) :=
  (fullWindow X F B).filter fun z => 1/X^2 ≤ ‖sourceCoeff s k f c X z‖

lemma kept_slice (fp : 1 ≤ F) (big : (q:ℝ)*F ≤ X^(1/2:ℝ)) :
    ((kept s k f c X F B).filter fun z => z.1.1 = q) =
      (significant q (windowHeight X F B) s k f c X).image toSource := by
  ext z
  constructor
  · rcases z with ⟨⟨n,χ⟩,j⟩
    intro hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    change n = q at e
    subst n
    obtain ⟨w,l⟩ := mem_filter.mp m
    obtain ⟨_,t,p⟩ := conductor_mem.mp w
    exact mem_image.mpr ⟨(Additive.ofMul χ,j),significant_iff.mpr ⟨p,t,l⟩,rfl⟩
  · intro hz
    obtain ⟨y,m,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨source_mem fp big m,(significant_iff.mp m).2.2⟩,rfl⟩

variable {T : Type*} [AddCommMonoid T]

lemma sum_kept (x : 1 < X) (fp : 1 ≤ F) (g : SourcePoint → T) :
    (∑ z ∈ kept s k f c X F B, g z) =
    ∑ i ∈ range (maxSource X F), ∑ z ∈ significant (i+1) (windowHeight X F B) s k f c X,
      g (toSource z) := by
  let a := fun z : SourcePoint => z.1.1-1
  have h : ∀ z ∈ kept s k f c X F B, a z ∈ range (maxSource X F) := by
    intro z hz
    have t := (conductor_mem.mp (mem_filter.mp hz).1).1
    unfold a
    exact mem_range.mpr (by omega)
  refine (sum_fiberwise_of_maps_to h g).symm.trans ?_
  refine sum_congr rfl fun i hi => ?_
  have b := from_window (q:=i+1) x fp (mem_range.mp hi)
  have e : ((kept s k f c X F B).filter fun z => a z = i) =
      ((kept s k f c X F B).filter fun z => z.1.1 = i+1) := by
    refine filter_congr fun z hz => ?_
    have p := (conductor_mem.mp (mem_filter.mp hz).1).1.1
    unfold a
    omega
  rw [e,kept_slice fp b,sum_image (toSource_injective _).injOn]

set_option maxRecDepth 4000 in
theorem AllSources.split (b : AllSources s k f hc X F B δ θ ν σ K)
    (x : 1 < X) (fp : 1 ≤ F) (g : SourcePoint → T) :
    (∑ z ∈ fullWindow X F B, g z) =
      (∑ z ∈ fullWindow X F B with ‖sourceCoeff s k f c X z‖ < 1/X^2, g z) +
      ((∑ z ∈ picked s k f hc X F B σ, g z) +
      ∑ i ∈ range (maxSource X F), ∑ u ∈ leftKeys s k X (((i+1:ℕ):ℝ)*F) σ,
        ∑ z ∈ sampleLayer (i+1) (windowHeight X F B) s k f hc X u, g (toSource z)) := by
  let d := fun z => ‖sourceCoeff s k f c X z‖ < 1/X^2
  have t := (sum_filter_add_sum_filter_not (fullWindow X F B) d g).symm
  simp only [d,not_lt] at t
  refine t.trans (congrArg (_ + ·) ?_)
  have eq : picked s k f hc X F B σ =
      (kept s k f c X F B).filter fun z => z ∈ picked s k f hc X F B σ := by
    symm
    ext z
    rw [mem_filter,and_iff_right_iff_imp]
    intro m
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.1⟩
  change (∑ z ∈ kept s k f c X F B, g z) = _
  rw [eq,sum_filter,sum_kept x fp,sum_kept x fp,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have big := from_window (q:=i+1) x fp (mem_range.mp hi)
  have m := (b big).split_picked fp big (fun z => g (toSource z))
  rw [sum_filter] at m
  exact m

end

end GoldbachReview
end
