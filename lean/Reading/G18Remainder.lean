import G17Bands

/-! # 18　剩余层的四次矩

合并盒、导子与频带，得到全圆上的式 (23)。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace GoldbachReview

open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory
open Real Filter

section

/-! ### BandCount -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

def bandLayerCost (X T : ℝ) := T^3 * (300*(1+log X))^30

lemma bandLayerCost_nonneg {T : ℝ} (tp : 0 ≤ T) (X : ℝ) : 0 ≤ bandLayerCost X T := by
  unfold bandLayerCost
  positivity

lemma band_conductor_count (M : ℕ) :
    ((range M).filter fun n => n+1 ∣ q).card ≤ q.divisors.card := by
  apply card_le_card_of_injOn (fun n : ℕ => n+1)
  · intro n hn
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hn).2,NeZero.ne _⟩
  · exact fun _ _ _ _ h => Nat.succ.inj h

lemma band_key_count (xp : 1 < X) (hs : s.card ≤ 10) (k : ℕ → ℕ) (h σ : ℝ) :
    ((leftKeys s k X h σ).card:ℝ)^3 ≤ (300*(1+log X))^30 := by
  have a : (leftKeys s k X h σ).card ≤ (lastLevel X + 1)^s.card := by
    rw [← indexSet_card]
    exact card_filter_le _ _
  have b : ((leftKeys s k X h σ).card:ℝ) ≤ ((lastLevel X:ℝ)+1)^s.card := by exact_mod_cast a
  have e := b.trans ((pow_le_pow_right₀ (by simp : (1:ℝ) ≤ (lastLevel X:ℝ)+1) hs).trans
    (pow_le_pow_left₀ (by positivity) (lastLevel_bound xp) 10))
  exact (pow_le_pow_left₀ (by positivity) e 3).trans_eq (by rw [← pow_mul])

lemma band_point {T : ℝ} (xp : 1 < X) (hs : s.card ≤ 10)
    (ht : (q.divisors.card:ℝ) ≤ T) (x : ZMod q) (t : ℝ) :
    ‖arcRest q x.val s k a hc X F B σ K t‖^4 ≤
      bandLayerCost X T * ∑ n ∈ range (maxSource X F) with n+1 ∣ q,
        ∑ u ∈ leftKeys s k X (((n+1:ℕ):ℝ)*F) σ,
          ‖arcResponse q (sampleLayer (n+1) (windowHeight X F B) s k a hc X u)
            (boxCoeff s k a c X) K x t‖^4 := by
  simp only [arcRest,ZMod.natCast_zmod_val]
  refine (fourth_sum _ _).trans ?_
  rw [bandLayerCost,mul_assoc]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity)
    ((Nat.cast_le.mpr (band_conductor_count _)).trans ht) 3) ?_ (by positivity) (by
      have := (Nat.cast_nonneg _).trans ht
      positivity)
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  exact (fourth_sum _ _).trans (mul_le_mul_of_nonneg_right (band_key_count xp hs k _ σ)
    (by positivity))

end

section

/-! ### BandDenom -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

def bandBoxMass (q : ℕ) [NeZero q] (s : Finset ℕ) (k : ℕ → ℕ)
    (a : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g)
    (X F B σ : ℝ) (K : ℤ → ℝ → ℂ) (t : ℝ) :=
  ∑ x : ZMod q, ‖arcRest q x.val s k a hc X F B σ K t‖^4

lemma band_response_cont (ck : ∀ j, Continuous (K j)) :
    Continuous (arcResponseB s k a hc f q J X u K) := by
  refine continuous_finsetSum _ fun _ _ => Continuous.pow (Continuous.norm ?_) _
  exact continuous_finsetSum _ fun z _ => continuous_const.mul (ck z.2)

lemma band_box_cont (ck : ∀ j, Continuous (K j)) :
    Continuous (bandBoxMass q s k a hc X F B σ K) := by
  refine continuous_finsetSum _ fun _ _ => Continuous.pow (Continuous.norm ?_) _
  refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => ?_
  exact continuous_finsetSum _ fun z _ => continuous_const.mul (ck z.2)

lemma band_denom {T : ℝ} (xp : 1 < X) (hs : s.card ≤ 10)
    (ht : (q.divisors.card:ℝ) ≤ T) (ck : ∀ j, Continuous (K j)) (L R : ℝ) :
    (∫ t in Set.Icc L R, bandBoxMass q s k a hc X F B σ K t) ≤
      bandLayerCost X T * ∑ n ∈ range (maxSource X F) with n+1 ∣ q,
        ∑ u ∈ leftKeys s k X (((n+1:ℕ):ℝ)*F) σ,
          arcLayerIntegral s k a hc (n+1) q (windowHeight X F B) X u K
            (volume.restrict (Set.Icc L R)) := by
  let N := (range (maxSource X F)).filter fun n => n+1 ∣ q
  let U := fun n : ℕ => leftKeys s k X (((n+1:ℕ):ℝ)*F) σ
  let g := fun (n : ℕ) u => arcResponseB s k a hc (n+1) q (windowHeight X F B) X u K
  let μ := volume.restrict (Set.Icc L R)
  have m (n : ℕ) (u : Indices s) (_hu : u ∈ U n) : Integrable (g n u) μ :=
    (band_response_cont ck).integrableOn_Icc
  have d (n : ℕ) (_hn : n ∈ N) : Integrable (fun t => ∑ u ∈ U n, g n u t) μ :=
    integrable_finsetSum _ (m n)
  have p (t : ℝ) : bandBoxMass q s k a hc X F B σ K t ≤
      bandLayerCost X T * ∑ n ∈ N, ∑ u ∈ U n, g n u t := by
    refine (sum_le_sum fun x _ => band_point (k:=k) (a:=a) (hc:=hc) (F:=F) (B:=B)
      (σ:=σ) (K:=K) xp hs ht x t).trans_eq ?_
    rw [← mul_sum,sum_comm]
    congr 1
    exact sum_congr rfl fun _ _ => sum_comm
  refine (integral_mono (μ:=μ) (band_box_cont ck).integrableOn_Icc
    ((integrable_finsetSum N d).const_mul _) p).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ d]
  congr 1
  exact sum_congr rfl fun n _ => integral_finsetSum _ (m n)

end

section

/-! ### BandSwap -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

lemma band_multiples (M f : ℕ) (hf : 0 < f) (g b : ℕ → ℝ)
    (eq : ∀ k, g (f*(k+1)-1) = b k) :
    (∑ j ∈ range M with f ∣ j+1, g j) = ∑ k ∈ range (M/f), b k := by
  symm
  refine sum_bij (fun k _ => f*(k+1)-1) ?_ ?_ ?_ (fun k _ => (eq k).symm)
  · intro k hk
    have p := (Nat.le_div_iff_mul_le hf).mp
      (show k+1 ≤ M/f from mem_range.mp hk)
    rw [mul_comm] at p
    have v := Nat.mul_pos hf (Nat.succ_pos k)
    rw [mem_filter,mem_range,Nat.sub_add_cancel v]
    exact ⟨lt_of_lt_of_le (Nat.sub_lt v (by decide : (0:ℕ)<1)) p,Nat.dvd_mul_right _ _⟩
  · intro i _ j _ e
    have a := Nat.mul_pos hf (Nat.succ_pos i)
    have c := Nat.mul_pos hf (Nat.succ_pos j)
    have h := congrArg (fun n : ℕ => n+1) e
    rw [Nat.sub_add_cancel a,Nat.sub_add_cancel c] at h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hf h)
  · intro j hj
    obtain ⟨h,⟨k,e⟩⟩ := mem_filter.mp hj
    rw [mem_range] at h
    have kp : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at e)
    refine ⟨k-1,mem_range.mpr ?_,by rw [Nat.sub_add_cancel kp,← e]; simp⟩
    change k-1+1 ≤ M/f
    rw [Nat.sub_add_cancel kp,Nat.le_div_iff_mul_le hf,mul_comm,← e]
    exact h

lemma band_multiples_nezero (M f : ℕ) [NeZero f] (g : ∀ q : ℕ, [NeZero q] → ℝ) :
    (∑ j ∈ range M with f ∣ j+1, g (j+1)) = ∑ k ∈ range (M/f), g (f*(k+1)) := by
  refine band_multiples M f (NeZero.pos f) _ _ fun k => ?_
  have t (x y : ℕ) [NeZero x] [NeZero y] (e : x=y) : g x = g y := by
    subst y
    rfl
  exact t _ _ (Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos f) (Nat.succ_pos k)))

theorem band_swap (s : Finset ℕ) (k : ℕ → ℕ)
    (a : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g)
    (X F B σ : ℝ) (K : ℤ → ℝ → ℂ) (μ : Measure ℝ) :
    (∑ j ∈ range (maxSource X F),
      ∑ n ∈ range (maxSource X F) with n+1 ∣ j+1,
        ∑ u ∈ leftKeys s k X (((n+1:ℕ):ℝ)*F) σ,
          arcLayerIntegral s k a hc (n+1) (j+1) (windowHeight X F B) X u K μ) =
    arcRestTotal s k a hc X F B σ K μ := by
  simp_rw [sum_filter]
  rw [sum_comm,arcRestTotal]
  refine sum_congr rfl fun n _ => ?_
  let H : ∀ q : ℕ, [NeZero q] → ℝ := fun q _ =>
    ∑ u ∈ leftKeys s k X (((n+1:ℕ):ℝ)*F) σ,
      arcLayerIntegral s k a hc (n+1) q (windowHeight X F B) X u K μ
  rw [← sum_filter]
  refine (band_multiples_nezero (maxSource X F) (n+1) H).trans ?_
  unfold H
  rw [sum_comm]
  rw [show leftKeys s k X (((n+1:ℕ):ℝ)*F) σ =
    (indexSet s (lastLevel X)).filter (fun u => u ∈ leftKeys s k X (((n+1:ℕ):ℝ)*F) σ)
    from by ext; simp [leftKeys],sum_filter]
  rfl

end

section

/-! ### BandAll -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

def bandBoxTotal (s : Finset ℕ) (k : ℕ → ℕ)
    (a : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g)
    (X F B σ : ℝ) (K : ℤ → ℝ → ℂ) (L R : ℝ) :=
  ∑ j ∈ range (maxSource X F),
    ∫ t in Set.Icc L R, bandBoxMass (j+1) s k a hc X F B σ K t

theorem band_box_all {T : ℝ} (xp : 1 < X) (hs : s.card ≤ 10)
    (ht : ∀ q : ℕ, q ≤ maxSource X F → (q.divisors.card:ℝ) ≤ T)
    (ck : ∀ j, Continuous (K j)) (L R : ℝ) :
    bandBoxTotal s k a hc X F B σ K L R ≤
      bandLayerCost X T * arcRestTotal s k a hc X F B σ K (volume.restrict (Set.Icc L R)) := by
  rw [bandBoxTotal,← band_swap,mul_sum]
  exact sum_le_sum fun j hj => band_denom xp hs (ht (j+1) (mem_range.mp hj)) ck L R

lemma band_kernel_cont {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) :
    Continuous (arcKernel hw X W j) := by
  have a := packet_continuous hw X W {j} (fun _ => 1) ⟨1,1⟩
  have e : sourcePacket hw X W {j} (fun _ => 1) ⟨1,1⟩ = arcKernel hw X W j := by
    funext t
    simp [sourcePacket]
  rwa [e] at a

end

section

/-! ### BandFold -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

lemma band_fold_four (xp : 1 < X) (η : ℝ) (g : BoxFunc) :
    ‖arcFold X η g‖^4 ≤ foldCost X ^ 3 *
      ∑ r ∈ range 5, ∑ u ∈ activeSet (slots r) (depth X) X η, ‖g r u‖^4 := by
  let G := ∑ r ∈ range 5, ∑ u ∈ activeSet (slots r) (depth X) X η, ‖g r u‖^4
  let D := (8*(1+log X))^10
  have dp : 0 ≤ D := by unfold D; positivity
  have gp : 0 ≤ G := by unfold G; positivity
  have v (r : ℕ) (hr : r < 5) :
      ‖∑ u ∈ activeSet (slots r) (depth X) X η, g r u‖^2 ≤ √(D^3*G) := by
    apply le_sqrt_of_sq_le
    rw [← pow_mul]
    refine (fourth_sum _ _).trans (mul_le_mul
      (pow_le_pow_left₀ (by positivity) (active_count_log (slots_small hr) xp η) 3) ?_
      (by positivity) (by positivity))
    exact single_le_sum (f:=fun k => ∑ u ∈ activeSet (slots k) (depth X) X η, ‖g k u‖^4)
      (fun _ _ => by positivity) (mem_range.mpr hr)
  have t : ‖arcFold X η g‖^2 ≤ 1024*√(D^3*G) :=
    five_norm_sq _ _ _ _ _ _ (by positivity) (v 0 (by decide)) (v 1 (by decide))
      (v 2 (by decide)) (v 3 (by decide)) (v 4 (by decide))
  rw [show 4=2*2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) t 2).trans ?_
  rw [mul_pow,sq_sqrt (by positivity),foldCost,mul_pow 1024 _ 3]
  rw [mul_assoc (1024^3:ℝ)]
  exact mul_le_mul_of_nonneg_right (by norm_num : (1024:ℝ)^2 ≤ 1024^3) (show 0 ≤ D^3*G by positivity)

def bandFamily (X η F B σ : ℝ) (v : ℝ → ℝ) (r : ℕ) (u : Indices (slots r))
    (q : ℕ) [NeZero q] (t : ℝ) :=
  ∑ x : ZMod q, ‖arcLeftAt q x.val (primeCutoff_smooth η) X (v t) F B σ r u‖^4

def bandOther (X η F B σ : ℝ) (v : ℝ → ℝ) (q : ℕ) [NeZero q] (t : ℝ) :=
  ∑ x : ZMod q, ‖arcOtherSum q x.val X η (v t) F B σ‖^4

lemma band_other_four (xp : 1 < X) (η F B σ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    bandOther X η F B σ v q t ≤ foldCost X ^ 3 *
      ∑ r ∈ range 5, ∑ u ∈ activeSet (slots r) (depth X) X η, bandFamily X η F B σ v r u q t := by
  refine (sum_le_sum (s:=univ) fun x _ =>
    band_fold_four xp η (arcLeftAt q (x:ZMod q).val (primeCutoff_smooth η) X (v t) F B σ)).trans_eq ?_
  rw [← mul_sum,sum_comm]
  refine congrArg (fun z => foldCost X ^ 3 * z) (sum_congr rfl fun r _ => ?_)
  exact sum_comm

lemma band_family_mass (X η F B σ : ℝ) (v : ℝ → ℝ) (r : ℕ) (u : Indices (slots r)) :
  bandFamily X η F B σ v r u q = bandBoxMass q (slots r) (extendIndex u)
    (ingredients (muCut X) r) standardCutoff_smooth X F B σ
    (fun j t => arcKernel (primeCutoff_smooth η) X (volumeScale (slots r) (extendIndex u)) j (v t)) := by
  funext t
  simp only [bandFamily,arcLeftAt,bandBoxMass,arcRest,arcResponse]

end

section

/-! ### BandCombined -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

variable {v : ℝ → ℝ}

lemma band_other_cont (hv : Continuous v) (a : ℕ) :
    Continuous (fun t => arcOtherSum q a X η (v t) F B σ) := by
  have g (r : ℕ) : Continuous (fun t => ∑ u ∈ activeSet (slots r) (depth X) X η,
      arcLeftAt q a (primeCutoff_smooth η) X (v t) F B σ r u) := by
    refine continuous_finsetSum _ fun u _ => ?_
    unfold arcLeftAt arcRest arcResponse
    refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => ?_
    exact continuous_finsetSum _ fun z _ =>
      continuous_const.mul ((band_kernel_cont (primeCutoff_smooth η) _ _ z.2).comp hv)
  unfold arcOtherSum arcFold
  exact (((((g 0).const_mul 5).sub ((g 1).const_mul 10)).add
    ((g 2).const_mul 10)).sub ((g 3).const_mul 5)).add (g 4)

lemma band_other_mass_cont (hv : Continuous v) :
    Continuous (bandOther X η F B σ v q) :=
  continuous_finsetSum _ fun _ _ => (band_other_cont hv _).norm.pow _

def bandCombined (X η F B σ : ℝ) (v : ℝ → ℝ) (L R : ℝ) :=
  ∑ j ∈ range (maxSource X F), ∫ t in Set.Icc L R, bandOther X η F B σ v (j+1) t

lemma band_combined (xp : 1 < X) (hv : Continuous v) (η F B σ L R : ℝ) :
    bandCombined X η F B σ v L R ≤ foldCost X ^ 3 *
    ∑ r ∈ range 5, ∑ u ∈ activeSet (slots r) (depth X) X η,
      bandBoxTotal (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
        X F B σ (fun j t => arcKernel (primeCutoff_smooth η) X
          (volumeScale (slots r) (extendIndex u)) j (v t)) L R := by
  let S := fun r => activeSet (slots r) (depth X) X η
  let Z : ∀ (r : ℕ), Indices (slots r) → ∀ q : ℕ, [NeZero q] → ℝ → ℝ := fun r u q _ =>
    bandBoxMass q (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
      X F B σ (fun j t => arcKernel (primeCutoff_smooth η) X
        (volumeScale (slots r) (extendIndex u)) j (v t))
  let μ := volume.restrict (Set.Icc L R)
  have part (j : ℕ) : (∫ t, bandOther X η F B σ v (j+1) t ∂μ) ≤
      foldCost X ^ 3 * ∑ r ∈ range 5, ∑ u ∈ S r, ∫ t, Z r u (j+1) t ∂μ := by
    have m (r : ℕ) (u : Indices (slots r)) (_hu : u ∈ S r) : Integrable (Z r u (j+1)) μ :=
      (band_box_cont (fun j => (band_kernel_cont (primeCutoff_smooth η) _ _ j).comp hv)).integrableOn_Icc
    have w (r : ℕ) (_hr : r ∈ range 5) : Integrable
        (fun t => ∑ u ∈ S r, Z r u (j+1) t) μ := integrable_finsetSum _ (m r)
    refine (integral_mono (μ:=μ) (band_other_mass_cont hv).integrableOn_Icc
      ((integrable_finsetSum _ w).const_mul (foldCost X ^ 3)) (fun t => ?_)).trans_eq ?_
    · simpa only [band_family_mass] using band_other_four (q:=j+1) xp η F B σ v t
    rw [integral_const_mul,integral_finsetSum _ w]
    exact congrArg (fun y => foldCost X ^ 3 * y)
      (sum_congr rfl fun r _ => integral_finsetSum _ (m r))
  refine (sum_le_sum (s:=range (maxSource X F)) fun j _ => part j).trans_eq ?_
  rw [← mul_sum,sum_comm]
  exact congrArg (fun y => foldCost X ^ 3 * y) (sum_congr rfl fun _ _ => sum_comm)

end

section

/-! ### BandCost -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

def bandTotalCost (X T : ℝ) := foldCost X ^ 4 * bandLayerCost X T

lemma band_combined_bound {T Y : ℝ} {v : ℝ → ℝ}
    (xp : 1 < X) (hv : Continuous v) (yp : 0 ≤ Y) (hp : 0 ≤ H)
    (ht : ∀ q : ℕ, q ≤ maxSource X F → (q.divisors.card:ℝ) ≤ T)
    (h : ∀ r : ℕ, r < 5 → ∀ u ∈ activeSet (slots r) (depth X) X η,
      Y * arcRestTotal (slots r) (extendIndex u) (ingredients (muCut X) r) standardCutoff_smooth
        X F B σ (fun j t => arcKernel (primeCutoff_smooth η) X
          (volumeScale (slots r) (extendIndex u)) j (v t))
        (volume.restrict (Set.Icc L R)) ≤ H) :
    Y * bandCombined X η F B σ v L R ≤ bandTotalCost X T * H := by
  have tp := (Nat.cast_nonneg _).trans (ht 0 (Nat.zero_le _))
  have cp := bandLayerCost_nonneg tp X
  have dp := foldCost_nonneg X
  refine (mul_le_mul_of_nonneg_left (band_combined xp hv η F B σ L R) yp).trans ?_
  rw [mul_left_comm Y,bandTotalCost,pow_succ _ 3,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg dp 3)
  rw [mul_sum]
  let A := (8*(1+log X))^10
  have ap : 0 ≤ A := by unfold A; positivity
  refine (sum_le_sum (g:=fun _ => A*(bandLayerCost X T*H)) ?_).trans ?_
  · intro r hr
    rw [mul_sum]
    have b := mem_range.mp hr
    refine (sum_le_sum (g:=fun _ => bandLayerCost X T*H) ?_).trans ?_
    · intro u hu
      refine (mul_le_mul_of_nonneg_left (band_box_all xp (slots_small b) ht
        (fun j => (band_kernel_cont (primeCutoff_smooth η) _ _ j).comp hv) L R) yp).trans ?_
      rw [mul_left_comm Y]
      exact mul_le_mul_of_nonneg_left (h r b u hu) cp
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (active_count_log (slots_small b) xp η) (mul_nonneg cp hp)
  · rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (5:ℝ) ≤ 1024) ap) (mul_nonneg cp hp)

end

section

/-! ### BandEndpoint -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

/-- All conductors, all layers and all five box families are added before the fourth power.
    The common outer sum runs over 1 ≤ q ≤ maxSource X F and all residues modulo q. -/
theorem band_large_fourth :
    ∃ D : ℝ, 0 < D ∧ ∀ {X G F B δ θ ν σ A C T : ℝ},
    GaussReduction X G B δ θ ν σ A C →
      1 ≤ F → F ≤ X^(1/2:ℝ) →
      (∀ q : ℕ, q ≤ maxSource X F → (q.divisors.card:ℝ) ≤ T) →
      ∀ y : ℝ, F ≤ |y| →
      F * bandCombined X (primeWidth X G) F B σ (fun t => y*t) 1 2 ≤
        bandTotalCost X T * (arcLoss X (arcMellinCost (D / primeWidth X G ^ 5)) *
          (log X ^ C * X^(-(ν+θ)/2))) := by
  obtain ⟨D,dp,h⟩ := actual_large_band
  refine ⟨D,dp,?_⟩
  intro X G F B δ θ ν σ A C T b fp fu ht y fy
  have xp := b.scale
  have xl := log_pos xp
  have x := zero_lt_one.trans xp
  have p := b.width.1
  refine band_combined_bound xp (by fun_prop) (zero_le_one.trans fp) ?_ ht (h b fp fu y fy)
  exact mul_nonneg (arcLoss_nonneg xp (by unfold arcMellinCost; positivity)) (by positivity)

theorem band_unit_fourth :
    ∃ D : ℝ, 0 < D ∧ ∀ {X G B δ θ ν σ A C T : ℝ},
    GaussReduction X G B δ θ ν σ A C →
      (∀ q : ℕ, q ≤ maxSource X 1 → (q.divisors.card:ℝ) ≤ T) →
      bandCombined X (primeWidth X G) 1 B σ (fun t => t) (-2) 2 ≤
        bandTotalCost X T * (arcLoss X (4 * arcLowCost (D / primeWidth X G ^ 2) ^ 4) *
          (log X ^ C * X^(-(ν+θ)/2))) := by
  obtain ⟨D,dp,h⟩ := actual_unit_band
  refine ⟨D,dp,?_⟩
  intro X G B δ θ ν σ A C T b ht
  have xp := b.scale
  have xl := log_pos xp
  have x := zero_lt_one.trans xp
  rw [← one_mul (bandCombined ..)]
  refine band_combined_bound xp continuous_id zero_le_one ?_ ht ?_
  · exact mul_nonneg (arcLoss_nonneg xp (by positivity)) (by positivity)
  · intro r hr u hu
    rw [one_mul]
    exact h b r hr u hu

end

section

/-! ### BandLocal -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

variable {y G t x : ℝ} {i : ℕ}

def bandBudget (X G D₁ D₂ T : ℝ) :=
  ((depth X:ℝ)+1)*2*bandTotalCost X T *
    (arcLoss X (4*arcLowCost (D₁ / primeWidth X G ^ 2) ^ 4) +
      2 * arcLoss X (arcMellinCost (D₂ / primeWidth X G ^ 5)))

def bandRead (X η F B σ y L R : ℝ) (q a : ℕ) [NeZero q] (t : ℝ) :=
  (Set.Icc L R).indicator (fun u => ‖arcOtherSum q a X η (y*u) F B σ‖^4) t

def bandLocal (X η F B σ y L R : ℝ) (q a : ℕ) [NeZero q] (z x : ℝ) :=
  bandRead X η F B σ y L R q a ((X/y)*(x-z))

lemma band_local_nonneg (X η F B σ y L R : ℝ) (q a : ℕ) [NeZero q] (z x : ℝ) :
    0 ≤ bandLocal X η F B σ y L R q a z x := by
  unfold bandLocal bandRead
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

lemma band_local_int (xp : 0 < X) (yn : y ≠ 0) (η F B σ L R : ℝ)
    (q a : ℕ) [NeZero q] (z : ℝ) : Integrable (bandLocal X η F B σ y L R q a z) := by
  have h : Integrable (bandRead X η F B σ y L R q a) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (((band_other_cont (v:=fun u => y*u) (by fun_prop) a).norm.pow 4).integrableOn_Icc)
  exact ((integrable_comp_mul_left_iff _ (div_ne_zero xp.ne' yn)).mpr h).comp_sub_right z

lemma band_local_area (xp : 0 < X) (η F B σ y L R : ℝ) (q a : ℕ) [NeZero q] (z : ℝ) :
    X * (∫ x, bandLocal X η F B σ y L R q a z x) =
      |y| * ∫ u in Set.Icc L R, ‖arcOtherSum q a X η (y*u) F B σ‖^4 := by
  let h := bandRead X η F B σ y L R q a
  have e := integral_sub_right_eq_self (fun x => h ((X/y)*x)) z (μ:=volume)
  change X * (∫ x, h ((X/y)*(x-z))) = _
  rw [e,Measure.integral_comp_mul_left,inv_div,abs_div,abs_of_pos xp,smul_eq_mul,← mul_assoc,
    show X*(|y|/X) = |y| by field_simp]
  unfold h bandRead
  rw [integral_indicator measurableSet_Icc]

end

section

/-! ### BandSweep -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

variable {y G t x : ℝ} {i : ℕ}

def bandCover (X η F B σ y L R : ℝ) (q : ℕ) [NeZero q] (a : ZMod q) (x : ℝ) :=
  bandLocal X η F B σ y L R q a.val ((a.val:ℝ)/q) x +
  bandLocal X η F B σ y L R q a.val ((a.val:ℝ)/q+1) x

def bandSweep (X η F B σ y L R x : ℝ) :=
  ∑ j ∈ range (maxSource X F), ∑ a : ZMod (j+1),
    bandCover X η F B σ y L R (j+1) a x

lemma band_cover_nn (X η F B σ y L R : ℝ) (q : ℕ) [NeZero q] (a : ZMod q) (x : ℝ) :
    0 ≤ bandCover X η F B σ y L R q a x :=
  add_nonneg (band_local_nonneg ..) (band_local_nonneg ..)

lemma band_sweep_nn (X η F B σ y L R x : ℝ) :
    0 ≤ bandSweep X η F B σ y L R x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => band_cover_nn ..

lemma band_sweep_area (xp : 0 < X) (yn : y ≠ 0) (η F B σ L R : ℝ) :
    Integrable (bandSweep X η F B σ y L R) ∧
    X * (∫ x, bandSweep X η F B σ y L R x) =
      2*(|y| * bandCombined X η F B σ (fun t => y*t) L R) := by
  let g := bandCover X η F B σ y L R
  have c (q : ℕ) [NeZero q] (a : ZMod q) (_ : a ∈ univ) :
      Integrable (g q a) :=
    (band_local_int xp yn η F B σ L R q a.val _).add (band_local_int xp yn η F B σ L R q a.val _)
  have d (j : ℕ) (_ : j ∈ range (maxSource X F)) :
      Integrable (fun t => ∑ a : ZMod (j+1), g (j+1) a t) :=
    integrable_finsetSum _ (c (j+1))
  refine ⟨integrable_finsetSum _ d,?_⟩
  unfold bandSweep bandCombined
  rw [integral_finsetSum _ d,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have ih (a : ZMod (j+1)) (_ : a ∈ univ) :
      IntegrableOn (fun t => ‖arcOtherSum (j+1) a.val X η (y*t) F B σ‖^4) (Set.Icc L R) :=
    ((band_other_cont (v:=fun t => y*t) (by fun_prop) a.val).norm.pow 4).integrableOn_Icc
  unfold bandOther
  rw [integral_finsetSum _ (c (j+1)),integral_finsetSum _ ih,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold g bandCover
  rw [integral_add (band_local_int xp yn _ _ _ _ _ _ _ _ _)
    (band_local_int xp yn _ _ _ _ _ _ _ _ _),mul_add,band_local_area xp,band_local_area xp,two_mul]

end

section

/-! ### BandHit -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

variable {y G t x : ℝ} {i : ℕ}

lemma band_hit (yn : y ≠ 0) {a : ℕ} (ha : a ≤ q)
    (hq : q ≤ maxSource X F) (h : arcOffsetX X (q,a) x/y ∈ Set.Icc L R) :
    ‖arcOtherSum q a X η (arcOffsetX X (q,a) x) F B σ‖^4 ≤ bandSweep X η F B σ y L R x := by
  have hit : ‖arcOtherSum q a X η (arcOffsetX X (q,a) x) F B σ‖^4 =
      bandLocal X η F B σ y L R q (a:ZMod q).val ((a:ℝ)/q) x := by
    have eq : (X/y)*(x-(a:ℝ)/q) = arcOffsetX X (q,a) x/y := by
      simp only [arcOffsetX,div_mul_eq_mul_div]
    rw [bandLocal,eq,bandRead,Set.indicator_of_mem h,mul_div_cancel₀ _ yn]
    simp only [arcOtherSum,arcFold,arcLeftAt,arcRest,ZMod.natCast_zmod_val]
  have l : bandLocal X η F B σ y L R q (a:ZMod q).val ((a:ℝ)/q) x ≤
      bandCover X η F B σ y L R q (a:ZMod q) x := by
    unfold bandCover
    rcases ha.eq_or_lt with e | lt
    · subst a
      have p : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
      rw [div_self p,ZMod.natCast_self,ZMod.val_zero,
        Nat.cast_zero,zero_div,zero_add]
      exact le_add_of_nonneg_left (band_local_nonneg ..)
    · rw [ZMod.val_natCast_of_lt lt]
      exact le_add_of_nonneg_right (band_local_nonneg ..)
  rw [hit]
  refine l.trans ?_
  cases q with
  | zero => exact (NeZero.ne (0:ℕ) rfl).elim
  | succ j =>
    have m : j ∈ range (maxSource X F) := mem_range.mpr hq
    exact (single_le_sum (f:=fun u : ZMod (j+1) => bandCover X η F B σ y L R (j+1) u x)
      (fun _ _ => band_cover_nn ..) (mem_univ _)).trans
      (single_le_sum (f:=fun n => ∑ b : ZMod (n+1), bandCover X η F B σ y L R (n+1) b x)
        (fun _ _ => sum_nonneg fun _ _ => band_cover_nn ..) m)

end

section

/-! ### BandMajorant -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

variable {y G t x : ℝ} {i : ℕ}

def bandStage (X η B σ : ℝ) (i : ℕ) (x : ℝ) :=
  if i=0 then bandSweep X η 1 B σ 1 (-2) 2 x
  else bandSweep X η (2^i) B σ (2^i) 1 2 x + bandSweep X η (2^i) B σ (-(2^i)) 1 2 x

lemma band_stage_nn (X η B σ : ℝ) (i : ℕ) (x : ℝ) : 0 ≤ bandStage X η B σ i x := by
  unfold bandStage
  split
  · exact band_sweep_nn ..
  · exact add_nonneg (band_sweep_nn ..) (band_sweep_nn ..)

lemma band_major (xp : 1 < X) (G B σ : ℝ) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    circleOther X G B σ x ^ 4 ≤ ∑ i ∈ range (depth X+1), bandStage X (primeWidth X G) B σ i x := by
  have h : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  obtain ⟨⟨q,a⟩,m,i,hi,t⟩ := tile_cover xp.le h
  obtain ⟨⟨p,_⟩,l,_⟩ := arcList_iff.mp m
  let inst : NeZero q := ⟨Nat.ne_of_gt p⟩
  have u : q ≤ maxSource X (2^i) := by
    unfold maxSource
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity),← sqrt_eq_rpow]
    exact tile_size m t
  refine le_trans ?_ (single_le_sum (f:=fun i => bandStage X (primeWidth X G) B σ i x)
    (fun _ _ => band_stage_nn ..) hi)
  rw [circleOther,circlePart_on _ xp h m t,bandStage]
  obtain ⟨e,d⟩ := tile_bounds t
  by_cases b : i = 0
  · subst i
    rw [ite_eq_left rfl,pow_zero]
    rw [pow_zero] at u e
    exact band_hit one_ne_zero l u (by rw [div_one]; exact _root_.abs_le.mp (by linarith))
  rw [ite_eq_right b]
  have fp : 0 < (2:ℝ)^i := by positivity
  have y := d b
  rcases le_total 0 (arcOffsetX X (q,a) x) with pos|neg
  · rw [abs_of_nonneg pos] at e y
    refine (band_hit fp.ne' l u ?_).trans (le_add_of_nonneg_right (band_sweep_nn ..))
    exact ⟨(le_div_iff₀ fp).mpr (by linarith),(div_le_iff₀ fp).mpr e.le⟩
  · rw [abs_of_nonpos neg] at e y
    refine (band_hit (neg_ne_zero.mpr fp.ne') l u ?_).trans (le_add_of_nonneg_left (band_sweep_nn ..))
    rw [div_neg,← neg_div]
    exact ⟨(le_div_iff₀ fp).mpr (by linarith),(div_le_iff₀ fp).mpr e.le⟩

end

section

/-! ### BandArea -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

variable {y G t x : ℝ} {i : ℕ}

lemma band_stage_area {D U : ℝ} (xp : 1 < X) (dp : 0 ≤ D) (up : 0 ≤ U)
    (un : bandCombined X η 1 B σ (fun t => t) (-2) 2 ≤ U)
    (big : ∀ {F : ℝ}, 1 ≤ F → F ≤ X^(1/2:ℝ) → ∀ y : ℝ, F ≤ |y| →
      F * bandCombined X η F B σ (fun t => y*t) 1 2 ≤ D)
    (i : ℕ) : Integrable (bandStage X η B σ i) ∧
    X * (∫ x, bandStage X η B σ i x) ≤ 2*(U+2*D) := by
  have xp' := zero_lt_one.trans xp
  by_cases b : i=0
  · have e : bandStage X η B σ i = bandSweep X η 1 B σ 1 (-2) 2 := by
      funext x
      simp [bandStage,b]
    rw [e]
    obtain ⟨a,r⟩ := band_sweep_area xp' one_ne_zero η 1 B σ (-2) 2
    simp only [abs_one,one_mul] at r
    exact ⟨a,by linarith⟩
  let F := (2:ℝ)^i
  have fp : 1 ≤ F := one_le_pow₀ (by norm_num)
  have p := zero_lt_one.trans_le fp
  have e : bandStage X η B σ i = fun x => bandSweep X η F B σ F 1 2 x +
      bandSweep X η F B σ (-F) 1 2 x := by
    funext x
    simp only [bandStage,ite_eq_right b,F]
  rw [e]
  obtain ⟨a,r⟩ := band_sweep_area xp' p.ne' η F B σ 1 2
  obtain ⟨c,t⟩ := band_sweep_area xp' (neg_ne_zero.mpr p.ne') η F B σ 1 2
  refine ⟨a.add c,?_⟩
  rw [integral_add a c,mul_add,r,t,abs_neg,abs_of_pos p]
  rcases le_or_gt F (X^(1/2:ℝ)) with hi|hi
  · have u := big fp hi F (by rw [abs_of_pos p])
    have v := big fp hi (-F) (by rw [abs_neg,abs_of_pos p])
    linarith only [u,v,up]
  · have z : maxSource X F = 0 := Nat.floor_eq_zero.mpr
      ((div_lt_iff₀ p).mpr (by linarith))
    simp only [bandCombined,z,range_zero,sum_empty,mul_zero,add_zero]
    positivity

lemma band_circle_area {D U : ℝ} (xp : 1 < X) (G : ℝ) (dp : 0 ≤ D) (up : 0 ≤ U)
    (un : bandCombined X (primeWidth X G) 1 B σ (fun t => t) (-2) 2 ≤ U)
    (big : ∀ {F : ℝ}, 1 ≤ F → F ≤ X^(1/2:ℝ) → ∀ y : ℝ, F ≤ |y| →
      F * bandCombined X (primeWidth X G) F B σ (fun t => y*t) 1 2 ≤ D) :
    IntegrableOn (fun x => circleOther X G B σ x ^ 4) (Set.Ioc 0 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, circleOther X G B σ x ^ 4) ≤
      ((depth X:ℝ)+1)*(2*(U+2*D)) := by
  let S := range (depth X+1)
  let f := bandStage X (primeWidth X G) B σ
  have p (i : ℕ) := band_stage_area xp dp up un big i
  have m (i : ℕ) (_ : i ∈ S) : Integrable (f i) := (p i).1
  have g := integrable_finsetSum S m
  have e := setIntegral_le_integral (s:=Set.Ioc (0:ℝ) 1) g
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => band_stage_nn ..)
  have a : ∀ᵐ x ∂volume.restrict (Set.Ioc (0:ℝ) 1),
      circleOther X G B σ x ^ 4 ≤ ∑ i ∈ S, f i x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact band_major xp G B σ hx
  have i : IntegrableOn (fun x => circleOther X G B σ x ^ 4) (Set.Ioc 0 1) := g.integrableOn.mono'
    (((other_measurable X (primeWidth X G) B σ).pow_const 4).aestronglyMeasurable)
    (by
      filter_upwards [a] with x hx
      rw [Real.norm_of_nonneg (show 0 ≤ circleOther X G B σ x ^ 4 by positivity)]
      exact hx)
  refine ⟨i,(mul_le_mul_of_nonneg_left ((integral_mono_ae i g.integrableOn a).trans e)
    (zero_lt_one.trans xp).le).trans ?_⟩
  rw [integral_finsetSum _ m,mul_sum]
  exact (sum_le_sum (s:=S) fun j _ => (p j).2).trans_eq
    (by rw [sum_const,nsmul_eq_mul]; simp [S])

end

section

/-! ### BandCircle -/

variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

variable {y G t x : ℝ} {i : ℕ}

/-- Fourth moment on the original fundamental domain with the explicit losses
    from the divisor count, smooth cutoff, layer and box counts, and dyadic scales. -/
theorem band23 :
    ∃ D₁ D₂ : ℝ, 0 < D₁ ∧ 0 < D₂ ∧ ∀ {X G B δ θ ν σ A C T : ℝ},
    GaussReduction X G B δ θ ν σ A C →
    (∀ q : ℕ, (q:ℝ) ≤ X^(1/2:ℝ) → (q.divisors.card:ℝ) ≤ T) →
    IntegrableOn (fun x => circleOther X G B σ x ^ 4) (Set.Ioc 0 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, circleOther X G B σ x ^ 4) ≤
      bandBudget X G D₁ D₂ T * (log X ^ C * X^(-(ν+θ)/2)) := by
  obtain ⟨D₁,p₁,l⟩ := band_unit_fourth
  obtain ⟨D₂,p₂,u⟩ := band_large_fourth
  refine ⟨D₁,D₂,p₁,p₂,?_⟩
  intro X G B δ θ ν σ A C T b ht
  have x := b.scale
  have xp := zero_lt_one.trans x
  have y := log_pos x
  have t (F : ℝ) (fp : 1 ≤ F) (q : ℕ) (hq : q ≤ maxSource X F) : (q.divisors.card:ℝ) ≤ T := by
    refine ht q ?_
    by_cases e : q = 0
    · rw [e,Nat.cast_zero]
      positivity
    let inst : NeZero q := ⟨e⟩
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) fp).trans (from_window x fp hq)
  have tp : 0 ≤ T := (Nat.cast_nonneg _).trans (ht 0 (by simp; positivity))
  have cp : 0 ≤ bandTotalCost X T := mul_nonneg (by positivity) (bandLayerCost_nonneg tp X)
  have hp : 0 ≤ log X ^ C * X^(-(ν+θ)/2) := by positivity
  have w := b.width.1
  have d : 0 ≤ arcLoss X (arcMellinCost (D₂ / primeWidth X G ^ 5)) :=
    arcLoss_nonneg x (by unfold arcMellinCost; positivity)
  have v : 0 ≤ arcLoss X (4*arcLowCost (D₁ / primeWidth X G ^ 2) ^ 4) :=
    arcLoss_nonneg x (by positivity)
  obtain ⟨i,z⟩ := band_circle_area x G (mul_nonneg cp (mul_nonneg d hp))
    (mul_nonneg cp (mul_nonneg v hp)) (l b (t 1 le_rfl))
    (fun {F} fp fu => u b fp fu (t F fp))
  exact ⟨i,z.trans_eq (by unfold bandBudget; ring)⟩

end

end GoldbachReview
end
