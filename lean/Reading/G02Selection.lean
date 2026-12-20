import G01Energy

/-! # 02　选层的幂次条件

把乘积与分组的代价化为固定的正幂差，对应合稿式 (15) 至 (20)。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace GoldbachReview

open Finset

section
open scoped ComplexConjugate Classical
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
variable {q : ℕ} [NeZero q]

/-! ### JointPolynomial -/

def phase (q n : ℕ) : Sample q → ℂ := wave (n : ZMod q) (Real.log n/32)

omit [NeZero q] in
lemma ratioWave {n m a b : ℕ} {u : ZMod q} (z : Sample q)
    (hn : 0 < n) (hm : 0 < m) (_ha : 0 < a) (hb : 0 < b)
    (cross : n*b=m*a) (unit : IsUnit (m : ZMod q)) (res : (n : ZMod q) = u*m) :
    phase q n z * conj (phase q m z) = wave u (angle (a,b)) z := by
  have nr : 0 < (n : ℝ) := by exact_mod_cast hn
  have mr : 0 < (m : ℝ) := by exact_mod_cast hm
  have br : 0 < (b : ℝ) := by exact_mod_cast hb
  have quot : (a : ℝ)/b = (n : ℝ)/m := by
    rw [div_eq_div_iff br.ne' mr.ne']
    have h' : a*m=n*b := (Nat.mul_comm a m).trans cross.symm
    exact_mod_cast h'
  have arg : angle (a,b)*z.2 = Real.log n/32*z.2 + -(Real.log m/32*z.2) := by
    unfold angle
    dsimp only
    rw [quot, Real.log_div nr.ne' mr.ne']
    ring
  have cn : ch z (m : ZMod q) * conj (ch z (m : ZMod q)) = 1 := by
    rw [Complex.mul_conj', norm_char_eq_one_of_isUnit _ unit]
    norm_num
  unfold phase wave
  rw [arg, e_add, e_neg, Complex.star_def, res, map_mul, map_mul]
  calc
    _ = ch z u * (e (Real.log n/32*z.2) * conj (e (Real.log m/32*z.2))) *
        (ch z (m : ZMod q) * conj (ch z (m : ZMod q))) := by ring
    _ = _ := by rw [cn, mul_one]

/-- Geometric data of a disjoint assignment of pairs to ratio blocks.
    D is the upper edge of a dyadic interval. The blocks may be split
    once more to keep their logarithms inside half a period. -/
structure Cover {δ : Type*} (I : Finset ℕ) (T : Finset δ)
    (ratios : δ → Finset (ℕ × ℕ)) (u : ℕ × ℕ → ZMod q)
    (red : ℕ × ℕ → ℕ × ℕ) (idx : ℕ × ℕ → δ) (D : δ → ℝ) (M : ℝ) : Prop where
  bound : ∀ i ∈ I, 0 < i ∧ (i : ℝ) ≤ M ∧ IsUnit (i : ZMod q)
  valid : ∀ z ∈ I ×ˢ I, idx z ∈ T ∧ red z ∈ ratios (idx z)
  cross : ∀ z ∈ I ×ˢ I, z.1*(red z).2=z.2*(red z).1
  res : ∀ z ∈ I ×ˢ I, (z.1 : ZMod q) = u (red z) * z.2
  data : ∀ d ∈ T, RatioData (ratios d) u (D d)
  lower : ∀ d ∈ T, ∀ r ∈ ratios d, D d ≤ 2*(max r.1 r.2 : ℕ)
  upper : ∀ d ∈ T, D d ≤ M

variable {δ : Type*} {I : Finset ℕ} {T : Finset δ} {ratios : δ → Finset (ℕ × ℕ)}
  {u : ℕ × ℕ → ZMod q} {red : ℕ × ℕ → ℕ × ℕ} {idx : ℕ × ℕ → δ}
  {D : δ → ℝ} {M C : ℝ} {c : ℕ → ℂ}

omit [NeZero q] in
lemma Cover.weight (cov : Cover I T ratios u red idx D M)
    (hm : 0 < M) (coeff : ∀ n ∈ I, ‖c n‖ ≤ C)
    {d : δ} (hd : d ∈ T) {r : ℕ × ℕ} (hr : r ∈ ratios d) :
    (∑ z ∈ I ×ˢ I with idx z = d ∧ red z = r, ‖c z.1‖ * ‖c z.2‖)
      ≤ 2*C^2*M/D d := by
  have B := cov.data d hd
  apply copyWeight _ c (B.bounds r hr).1 (B.reduced r hr) B.pos hm (cov.lower d hd r hr)
  · intro z hz
    obtain ⟨h,_,e⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp h
    have hz1 := cov.bound _ h1
    have hz2 := cov.bound _ h2
    refine ⟨hz1.1, ?_, ?_⟩
    · rw [Nat.cast_max]
      exact max_le hz1.2.1 hz2.2.1
    · rw [← e]
      exact cov.cross z h
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hz).1
    exact ⟨coeff _ h₁, coeff _ h₂⟩

/-- Actual joint subproduct estimate of (12). The only inputs on the
    polynomial are coefficient size, support geometry and large values.
    No moment, sampling or multiplicity inequality is assumed. -/
theorem jointPolynomial (cov : Cover I T ratios u red idx D M)
    (hm : 0 < M) (coeff : ∀ n ∈ I, ‖c n‖ ≤ C)
    {W : Finset (Sample q)} {J : ℕ} {R V : ℝ}
    (hn : W.Nonempty) (hj : 1 ≤ J) (hw : Heights W J)
    (hr : 0 < R) (en : (W.addEnergy W : ℝ) = (W.card : ℝ)*R^2)
    (large : ∀ z ∈ W, V^2 ≤ ‖∑ n ∈ I, c n * phase q n z‖^2) :
    V^2 / M ≤ (T.card : ℝ) * (2*32*(2*C^2)) *
      max (√(((q:ℝ)*J)*W.card)/R) (M/R) := by
  have qp : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have jp : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  apply jointTest W (I ×ˢ I) T ratios red idx (fun i => wave (u i) (angle i))
    (fun z => ‖c z.1‖ * ‖c z.2‖) D hn (mul_pos qp jp) (by norm_num) hr hm
    (by positivity) en (fun z hz => (cov.valid z hz).1) (fun z hz => (cov.valid z hz).2)
    (fun d hd => (cov.data d hd).block hj hw) cov.upper
    (fun _ hd _ h => cov.weight hm coeff hd h)
  refine (cubicPolynomial W I c (phase q) V large (fun _ _ => wave_triple _ _)).trans ?_
  rw [sum_product]
  refine sum_le_sum fun n hn' => sum_le_sum fun m hm' => ?_
  have hnm : (n,m) ∈ I ×ˢ I := mem_product.mpr ⟨hn',hm'⟩
  obtain ⟨hd,hin⟩ := cov.valid _ hnm
  obtain ⟨a,b,_⟩ := (cov.data _ hd).bounds _ hin
  have ra (z : Sample q) := ratioWave z (cov.bound _ hn').1 (cov.bound _ hm').1 a b
    (cov.cross _ hnm) (cov.bound _ hm').2.2 (cov.res _ hnm)
  simp only [ra, Prod.mk.eta]
  exact le_rfl

end

section
open scoped Classical
variable {q : ℕ} {I : Finset ℕ} {M : ℝ}

/-! ### Dyadic -/

/-- M is an actual upper bound for the support, including any fixed dilation. -/
structure Support (q : ℕ) (I : Finset ℕ) (M : ℝ) : Prop where
  pos : 0 < M
  bound : ∀ n ∈ I, 0 < n ∧ (n : ℝ) ≤ M ∧ n.Coprime q
  width : ∀ n ∈ I, ∀ m ∈ I, |Real.log ((n : ℝ)/m)| ≤ 16

def reducePair (z : ℕ × ℕ) : ℕ × ℕ :=
  (z.1 / z.1.gcd z.2, z.2 / z.1.gcd z.2)

def residue (q : ℕ) (z : ℕ × ℕ) : ZMod q := (z.1 : ZMod q) * (z.2 : ZMod q)⁻¹
def height (r : ℕ × ℕ) := max r.1 r.2
def key (r : ℕ × ℕ) := (Nat.log 2 (height r), decide (0 ≤ angle r))
def shells (M : ℝ) := range (Nat.log 2 ⌊M⌋₊ + 1) ×ˢ (univ : Finset Bool)
def edge (M : ℝ) (d : ℕ × Bool) : ℝ := min M (2 * (2 : ℝ)^d.1)
def groupRatios (I : Finset ℕ) (d : ℕ × Bool) :=
  ((I ×ˢ I).filter fun z => key (reducePair z) = d).image reducePair

structure Reduced (q : ℕ) (M : ℝ) (r : ℕ × ℕ) : Prop where
  pos1 : 0 < r.1
  pos2 : 0 < r.2
  cop : r.1.Coprime r.2
  size : (height r : ℝ) ≤ M
  res : (r.1 : ZMod q) = residue q r * r.2
  small : |angle r| ≤ 1/2

lemma reductions (z : ℕ × ℕ) :
    (reducePair z).1 * z.1.gcd z.2 = z.1 ∧ (reducePair z).2 * z.1.gcd z.2 = z.2 :=
  ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left ..), Nat.div_mul_cancel (Nat.gcd_dvd_right ..)⟩

lemma reduceCross (z : ℕ × ℕ) : z.1*(reducePair z).2 = z.2*(reducePair z).1 := by
  obtain ⟨a,b⟩ := reductions z
  calc
    _ = (reducePair z).1 * z.1.gcd z.2 * (reducePair z).2 := by rw [a]
    _ = _ := by
      calc
        _ = (reducePair z).2 * z.1.gcd z.2 * (reducePair z).1 := by ring
        _ = _ := by rw [b]

lemma Support.reduce (S : Support q I M) {z : ℕ × ℕ} (hz : z ∈ I ×ˢ I) :
    Reduced q M (reducePair z) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  obtain ⟨p,hp,_⟩ := S.bound _ h₁
  obtain ⟨t,ht,ct⟩ := S.bound _ h₂
  have g := Nat.gcd_pos_of_pos_left z.2 p
  have a : 0 < (reducePair z).1 := Nat.div_pos (Nat.gcd_le_left _ p) g
  have b : 0 < (reducePair z).2 := Nat.div_pos (Nat.gcd_le_right _ t) g
  refine ⟨a, b, Nat.coprime_div_gcd_div_gcd g, ?_, ?_, ?_⟩
  · simp only [height, reducePair, Nat.cast_max]
    exact max_le (le_trans (Nat.cast_le.mpr (Nat.div_le_self _ _)) hp)
      (le_trans (Nat.cast_le.mpr (Nat.div_le_self _ _)) ht)
  · have c : (reducePair z).2.Coprime q := ct.of_dvd_left ⟨_, (reductions z).2.symm⟩
    rw [residue, mul_assoc, mul_comm _ ((reducePair z).2 : ZMod q),
      ZMod.coe_mul_inv_eq_one _ c, mul_one]
  · have br : 0 < ((reducePair z).2 : ℝ) := by exact_mod_cast b
    have tr : 0 < (z.2 : ℝ) := by exact_mod_cast t
    have e : ((reducePair z).1 : ℝ) / (reducePair z).2 = (z.1 : ℝ) / z.2 := by
      rw [div_eq_div_iff br.ne' tr.ne', mul_comm]
      exact_mod_cast (reduceCross z).symm
    rw [angle, e, abs_div, abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith [S.width _ h₁ _ h₂]

lemma Support.group {d : ℕ × Bool} (S : Support q I M) {r : ℕ × ℕ}
    (hr : r ∈ groupRatios I d) : Reduced q M r ∧ key r = d := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  exact ⟨S.reduce (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

lemma Support.cover (S : Support q I M) :
    Cover I (shells M) (groupRatios I) (residue q) reducePair (key ∘ reducePair) (edge M) M := by
  refine ⟨?_, ?_, fun z _ => reduceCross z, ?_, ?_, ?_, fun _ _ => min_le_left ..⟩
  · intro n hn
    obtain ⟨p,h,c⟩ := S.bound n hn
    exact ⟨p,h,(ZMod.isUnit_iff_coprime n q).mpr c⟩
  · intro z hz
    refine ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_univ _⟩,
      mem_image.mpr ⟨z, mem_filter.mpr ⟨hz,rfl⟩,rfl⟩⟩
    exact Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (Nat.le_floor (S.reduce hz).size))
  · intro z hz
    obtain ⟨a,b⟩ := reductions z
    have ac := congrArg (Nat.cast : ℕ → ZMod q) a
    have bc := congrArg (Nat.cast : ℕ → ZMod q) b
    rw [Nat.cast_mul, (S.reduce hz).res, mul_assoc] at ac
    rw [Nat.cast_mul] at bc
    rw [bc] at ac
    exact ac.symm
  · intro d _
    refine ⟨lt_min S.pos (by positivity), ?_, fun _ h => (S.group h).1.cop,
      fun _ h => (S.group h).1.res, ?_⟩
    · intro r hr
      obtain ⟨h, rfl⟩ := S.group hr
      have t : (height r : ℝ) ≤ edge M (key r) := by
        refine le_min h.size ?_
        change (height r : ℝ) ≤ 2 * (2:ℝ)^Nat.log 2 (height r)
        have l := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (height r)
        rw [pow_succ', Nat.mul_comm] at l
        rw [mul_comm]
        exact_mod_cast l.le
      rw [height, Nat.cast_max] at t
      exact ⟨h.pos1, h.pos2, (max_le_iff.mp t).1, (max_le_iff.mp t).2⟩
    · intro r hr w hw
      obtain ⟨h,e⟩ := S.group hr
      obtain ⟨g,f⟩ := S.group hw
      have sg : decide (0 ≤ angle r) = decide (0 ≤ angle w) := congrArg Prod.snd (e.trans f.symm)
      have hr' := abs_le.mp h.small
      have hw' := abs_le.mp g.small
      by_cases a : 0 ≤ angle r <;> by_cases b : 0 ≤ angle w <;>
        simp [a,b] at sg <;> apply abs_le.mpr <;> constructor <;> linarith
  · intro d _ r hr
    obtain ⟨h,rfl⟩ := S.group hr
    have hp : 0 < height r := h.pos1.trans_le (le_max_left ..)
    refine le_trans (min_le_right ..) ?_
    change 2 * (2 : ℝ)^Nat.log 2 (height r) ≤ 2 * (height r : ℝ)
    gcongr
    exact_mod_cast Nat.pow_log_le_self 2 hp.ne'

end

section
open scoped Classical ComplexConjugate
open LixiangAnalyticNumberTheory.SieveMethods

/-! ### Ordinary -/

/-- Finite duality with no conjugation convention imposed on the matrix. -/
theorem transposeSampling {α β : Type*} {I : Finset α} {W : Finset β}
    {t : α → β → ℂ} {B : ℝ} (hb : 0 ≤ B) (h : Sampling I t W B) (c : α → ℂ) :
    (∑ z ∈ W, ‖∑ i ∈ I, c i * t i z‖^2) ≤ B * ∑ i ∈ I, ‖c i‖^2 := by
  let A z := ∑ i ∈ I, c i * t i z
  let F i := ∑ z ∈ W, conj (A z) * t i z
  let U := ∑ z ∈ W, ‖A z‖^2
  have uz : 0 ≤ U := by unfold U; positivity
  have mass : (U : ℂ) = ∑ i ∈ I, c i * F i := by
    simp only [U, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', F, mul_sum]
    rw [sum_comm (s := I)]
    refine sum_congr rfl fun z _ => ?_
    rw [show A z = ∑ i ∈ I, c i * t i z from rfl, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have maj : U ≤ ∑ i ∈ I, ‖c i‖ * ‖F i‖ := by
    have h' := norm_sum_le I (fun i => c i * F i)
    rw [← mass, Complex.norm_real, Real.norm_of_nonneg uz] at h'
    simpa only [norm_mul] using h'
  have hF : (∑ i ∈ I, ‖F i‖^2) ≤ B * U := by
    simpa only [F, U, Complex.norm_conj] using h (fun z => conj (A z))
  change U ≤ _
  rcases uz.eq_or_lt with e|p
  · rw [← e]; positivity
  apply (mul_le_mul_iff_left₀ p).mp
  calc
    _ = U^2 := by ring
    _ ≤ _ := (sq_le_sq₀ uz (by positivity)).mpr maj
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq I (fun i => ‖c i‖) (fun i => ‖F i‖)
    _ ≤ (∑ i ∈ I, ‖c i‖^2) * (B * U) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = _ := by ring

variable {q : ℕ} [NeZero q] {I : Finset ℕ} {M : ℝ}
  {W : Finset (Sample q)} {J : ℕ}

lemma Support.directed (S : Support q I M) {n m : ℕ} (hn : n ∈ I) (hm : m ∈ I)
    (same : (n : ZMod q) = (m : ZMod q)) (gt : m < n) :
    (1 + 32*M/q)⁻¹ ≤ Real.log n/32 - Real.log m/32 := by
  have dvd : q ∣ n - m := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub gt.le, same, sub_self]
  have gap : (q:ℝ) + m ≤ n := by
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) dvd
    exact_mod_cast (show q + m ≤ n by omega)
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have np : 0 < (n:ℝ) := by exact_mod_cast (S.bound n hn).1
  have mp : 0 < (m:ℝ) := by exact_mod_cast (S.bound m hm).1
  have l := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/n by positivity)
  rw [Real.log_div mp.ne' np.ne'] at l
  have a : (1 + 32*M/q)⁻¹ ≤ (1 - (m:ℝ)/n)/32 := by
    have p := S.pos
    calc
      _ ≤ (q:ℝ)/n/32 := by field_simp; linarith [(S.bound n hn).2.1]
      _ ≤ _ := by field_simp; linarith
  linarith

theorem Support.spaced (S : Support q I M) (r : ZMod q) :
    WellSpacedModOne (I.filter fun n : ℕ => (n : ZMod q) = r) (fun n : ℕ => Real.log n/32)
      (1 + 32*M/q)⁻¹ := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have p := S.pos
  refine ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro n hn m hm ne
  obtain ⟨hn',en⟩ := mem_filter.mp hn
  obtain ⟨hm',em⟩ := mem_filter.mp hm
  have np : 0 < (n:ℝ) := by exact_mod_cast (S.bound n hn').1
  have mp : 0 < (m:ℝ) := by exact_mod_cast (S.bound m hm').1
  have narrow : |Real.log n/32 - Real.log m/32| ≤ 1/2 := by
    have h := S.width n hn' m hm'
    rw [Real.log_div np.ne' mp.ne'] at h
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith
  rw [distToInt_eq_abs_of_abs_le_half narrow]
  rcases lt_or_gt_of_ne ne with a|a
  · rw [abs_sub_comm]
    exact (S.directed hm' hn' (em.trans en.symm) a).trans (le_abs_self _)
  · exact (S.directed hn' hm' (en.trans em.symm) a).trans (le_abs_self _)

/-- First inequality of (6) for a fixed modulus, including arbitrary subsets
    of the character-height samples. The support has log width at most 16. -/
theorem ordinarySampling (S : Support q I M) (hj : 1 ≤ J) (hw : Heights W J) (c : ℕ → ℂ) :
    (∑ z ∈ W, ‖∑ n ∈ I, c n * phase q n z‖^2) ≤
      32 * ((q:ℝ)*J+M) * ∑ n ∈ I, ‖c n‖^2 := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have p := S.pos
  have j1 : (1 : ℝ) ≤ J := by exact_mod_cast hj
  refine transposeSampling (by positivity) ?_ c
  intro b
  refine (mixedSampling I (fun n : ℕ => (n : ZMod q)) (fun n : ℕ => Real.log n/32) hw S.spaced b).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [inv_inv]
  have tq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  calc
    _ ≤ (2*(J:ℝ)+(1+32*M/q))*q := by gcongr
    _ = (2*(J:ℝ)+1)*q + 32*M := by field_simp; ring
    _ ≤ _ := by nlinarith

end

section
open scoped Classical
open Real
variable {q : ℕ} [NeZero q] {W : Finset (Sample q)} {J : ℕ}

/-! ### LayerBridge -/

def radius (W : Finset (Sample q)) : ℝ := √((W.addEnergy W : ℝ)/W.card)

omit [NeZero q] in
theorem radiusFacts (hw : W.Nonempty) :
    1 ≤ radius W ∧ radius W ≤ W.card ∧
    (W.addEnergy W : ℝ) = (W.card : ℝ)*radius W^2 ∧
    √((W.card : ℝ)*W.addEnergy W) = (W.card : ℝ)*radius W := by
  have y1 : 1 ≤ (W.card : ℝ) := by exact_mod_cast hw.card_pos
  have y : 0 < (W.card : ℝ) := by linarith
  have hi : (W.addEnergy W : ℝ) ≤ (W.card : ℝ)^3 := by exact_mod_cast (energyRange W).2
  have lo : (W.card : ℝ)^2 ≤ (W.addEnergy W : ℝ) := by exact_mod_cast (energyRange W).1
  have en : (W.addEnergy W : ℝ) = (W.card : ℝ)*radius W^2 := by
    unfold radius
    rw [sq_sqrt (by positivity)]
    field_simp
  refine ⟨?_, ?_, en, ?_⟩
  · rw [radius, le_sqrt (by norm_num) (by positivity), le_div_iff₀ y]
    nlinarith
  · rw [radius, sqrt_le_iff, div_le_iff₀ y]
    exact ⟨y.le, by linarith⟩
  · rw [en, ← mul_assoc, ← sq, ← mul_pow, sqrt_sq (by unfold radius; positivity)]

lemma Heights.size (hj : 1 ≤ J) (hw : Heights W J) :
    (W.card : ℝ) ≤ 3 * ((q:ℝ)*J) := by
  let _ := Fintype.ofFinite (DirichletCharacter ℂ q)
  have sub : W ⊆ (univ : Finset (Additive (DirichletCharacter ℂ q))) ×ˢ
      Icc (-(J:ℤ)) (J:ℤ) := fun z hz => mem_product.mpr ⟨mem_univ _, mem_Icc.mpr (hw z hz)⟩
  have ct := card_le_card sub
  rw [card_product, card_univ, Fintype.card_additive, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Int.card_Icc] at ct
  have h₁ : ((J:ℤ)+1 - -(J:ℤ)).toNat ≤ 3*J := by omega
  have h := ct.trans (Nat.mul_le_mul (Nat.totient_le q) h₁)
  have d : W.card ≤ 3*(q*J) := h.trans_eq (by ring)
  exact_mod_cast d

/-- One subproduct with scale M and large value squared P*M. Its true
    support can extend up to A*M. K includes both losses explicitly. -/
structure Column (q : ℕ) (W : Finset (Sample q)) (M P K : ℝ) where
  I : Finset ℕ
  c : ℕ → ℂ
  C : ℝ
  A : ℝ
  dilation : 1 ≤ A
  supp : Support q I (A*M)
  coeff : ∀ n ∈ I, ‖c n‖ ≤ C
  large : ∀ z ∈ W, P*M ≤ ‖∑ n ∈ I, c n * phase q n z‖^2
  cost : (2*((Nat.log 2 ⌊A*M⌋₊:ℝ)+1)) * (2*32*(2*C^2)) * A^2 ≤ K

variable {M P K : ℝ}

omit [NeZero q] in
lemma Column.mass (B : Column q W M P K) :
    (∑ i ∈ B.I, ‖B.c i‖^2) ≤ B.A*M*B.C^2 := by
  have sub : B.I ⊆ Ioc 0 ⌊B.A*M⌋₊ := fun n hn => mem_Ioc.mpr
    ⟨(B.supp.bound n hn).1, Nat.le_floor (B.supp.bound n hn).2.1⟩
  have hc := card_le_card sub
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  calc
    _ ≤ ∑ _i ∈ B.I, B.C^2 := sum_le_sum fun i hi =>
      pow_le_pow_left₀ (norm_nonneg _) (B.coeff i hi) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc'.trans (Nat.floor_le B.supp.pos.le)) (sq_nonneg _)

theorem Column.ordinary (B : Column q W M P K) (hm : 0 < M)
    (hn : W.Nonempty) (hj : 1 ≤ J) (hw : Heights W J) :
    P ≤ K * max ((q:ℝ)*J/W.card) (M/W.card) := by
  have y : 0 < (W.card:ℝ) := by exact_mod_cast hn.card_pos
  have ap : 0 < B.A := by linarith [B.dilation]
  have cost : 64 * B.C^2 * B.A^2 ≤ K := by
    apply le_trans _ B.cost
    have nz : 0 ≤ (Nat.log 2 ⌊B.A*M⌋₊ : ℝ) := by positivity
    nlinarith [mul_nonneg nz (show 0 ≤ B.C^2 * B.A^2 by positivity)]
  let L := max ((q:ℝ)*J/W.card) (M/W.card)
  have l₁ := (div_le_iff₀ y).mp (show (q:ℝ)*J/W.card ≤ L from le_max_left ..)
  have l₂ := (div_le_iff₀ y).mp (show M/W.card ≤ L from le_max_right ..)
  have lp : 0 < L := by unfold L; positivity
  have bound : (q:ℝ)*J + B.A*M ≤ 2*B.A*(L*W.card) := by
    nlinarith [B.dilation, mul_le_mul_of_nonneg_left l₂ ap.le]
  apply (mul_le_mul_iff_left₀ (mul_pos hm y)).mp
  calc
    _ = ∑ _z ∈ W, P*M := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum B.large
    _ ≤ _ := ordinarySampling B.supp hj hw B.c
    _ ≤ 32*(2*B.A*(L*W.card))*(B.A*M*B.C^2) := by
      exact mul_le_mul (by gcongr) B.mass (by positivity) (by positivity)
    _ = 64*B.C^2*B.A^2*L*(M*W.card) := by ring
    _ ≤ _ := by change _ ≤ K*L*(M*W.card); gcongr

theorem Column.joint (B : Column q W M P K) (hm : 0 < M) (hp : 0 < P)
    (hn : W.Nonempty) (hj : 1 ≤ J) (hw : Heights W J) :
    P ≤ K * max (√(((q:ℝ)*J)*W.card)/radius W) (M/radius W) := by
  have ap : 0 < B.A := by linarith [B.dilation]
  obtain ⟨r,_,en,_⟩ := radiusFacts hn
  have rp : 0 < radius W := by linarith
  have pol := jointPolynomial B.supp.cover B.supp.pos B.coeff hn hj hw rp en
    (V := √(P*M)) (fun z hz => by rw [sq_sqrt (by positivity)]; exact B.large z hz)
  rw [sq_sqrt (by positivity), shells, card_product, card_range, card_univ, Fintype.card_bool] at pol
  push_cast at pol
  let L := max (√(((q:ℝ)*J)*W.card)/radius W) (M/radius W)
  have l₁ : √(((q:ℝ)*J)*W.card)/radius W ≤ L := le_max_left ..
  have l₂ : M/radius W ≤ L := le_max_right ..
  have lp : 0 < L := by unfold L; positivity
  have bound : max (√(((q:ℝ)*J)*W.card)/radius W) (B.A*M/radius W) ≤ B.A*L := by
    rw [mul_div_assoc]
    exact max_le (l₁.trans (le_mul_of_one_le_left lp.le B.dilation))
      (mul_le_mul_of_nonneg_left l₂ ap.le)
  calc
    P = P*M/(B.A*M)*B.A := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right pol ap.le
    _ ≤ (((Nat.log 2 ⌊B.A*M⌋₊:ℝ)+1)*2) * (2*32*(2*B.C^2)) * (B.A*L) * B.A := by gcongr
    _ = (2*((Nat.log 2 ⌊B.A*M⌋₊:ℝ)+1)) * (2*32*(2*B.C^2)) * B.A^2 * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right B.cost lp.le

section Family
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v m : ι → ℝ}

/-- Each subset, including the empty set, has a polynomial witness.
    No norm estimate or energy estimate for subproducts is an input. -/
structure Family (s : Finset ι) (v m : ι → ℝ) (W : Finset (Sample q)) (J : ℕ) (K : ℝ) where
  posV : ∀ i ∈ s, 0 < v i
  posM : ∀ i ∈ s, 0 < m i
  K3 : 3 ≤ K
  hn : W.Nonempty
  hj : 1 ≤ J
  hw : Heights W J
  column : ∀ a ⊆ s, Column q W (∏ i ∈ a, m i) (∏ i ∈ a, v i^2 / m i) K

omit [DecidableEq ι] in
theorem Family.layer (B : Family s v m W J K) :
    Layer s (fun i => v i^2/m i) m ((q:ℝ)*J) W.card (radius W) K := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have jp : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from B.hj)
  obtain ⟨r,ry,_⟩ := radiusFacts B.hn
  have hp : ∀ i ∈ s, 0 < v i^2 / m i := fun i h =>
    div_pos (pow_pos (B.posV i h) _) (B.posM i h)
  refine ⟨hp, B.posM, mul_pos qp jp, by exact_mod_cast B.hn.card_pos,
    B.K3, r, ry, B.hw.size B.hj, ?_, ?_⟩
  · exact fun a ha => (B.column a ha).ordinary (prod_pos fun i hi => B.posM i (ha hi))
      B.hn B.hj B.hw
  · exact fun a ha => (B.column a ha).joint (prod_pos fun i hi => B.posM i (ha hi))
      (prod_pos fun i hi => hp i (ha hi)) B.hn B.hj B.hw

end Family

end

section
open Real

/-! ### Exponents -/

variable {ι : Type*} {s : Finset ι} {P M : ι → ℝ}
  {H Y R K X U h θ ν σ : ℝ}

/-- Either (17) with the loss absorbed halfway down to θ, or (18) for
    every factor. This only asserts the alternative on one layer. -/
def saving (s : Finset ι) (P : ι → ℝ) (R h U X θ ν σ : ℝ) : Prop :=
  R^2/(h*U) ≤ X^(-(ν+θ)/2) ∨
    ∀ i ∈ s, P i * min (h^2) (h*U) * U^(1/32:ℝ) ≤ X^(1-σ)

lemma logMin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (min a b) = min (log a) (log b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, min_eq_left (log_le_log ha h)]
  · rw [min_eq_right h, min_eq_right (log_le_log hb h)]

theorem realise (hp : ∀ i ∈ s, 0 < P i) (hr : 0 < R) (hh : 0 < h) (hu : 0 < U)
    (hx : 0 < X) {b : ℝ}
    (margin : 12*log K ≤ (ν-θ)*log X) (hb : σ*log X ≤ b)
    (split : controlled s (fun i => log (P i)) (log R) (log h) (log U)
      (ν*log X) (log K) (log X) b) :
    saving s P R h U X θ ν σ := by
  rcases split with a|a
  · left
    rw [← log_le_log_iff (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_mul hh.ne' hu.ne', log_pow, log_rpow hx]
    push_cast
    linarith
  · right
    intro i hi
    have p := hp i hi
    have d := a i hi
    unfold fee at d
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul p.ne' (by positivity), logMin (by positivity) (by positivity),
      log_mul hh.ne' hu.ne', log_pow, log_rpow hu, log_rpow hx]
    push_cast
    linarith

structure Scales (s : Finset ι) (P M : ι → ℝ) (H Y R K X U h : ℝ) : Prop where
  layer : Layer s P M H Y R K
  x : 1 < X
  u : 0 < U
  f : 0 < h
  prod : (∏ i ∈ s, M i) ≤ X*K
  identity : U = X^2/((∏ i ∈ s, M i)*(∏ i ∈ s, P i))
  height : H ≤ X^(1/2:ℝ)*K
  band : H ≤ h*K
  single : ∀ i ∈ s, P i ≤ K * √((X^(1/2:ℝ)*K)/Y)

theorem Scales.logs (A : Scales s P M H Y R K X U h) :
    (∑ i ∈ s, log (M i)) ≤ log X+log K ∧
    log U = 2*log X - (∑ i ∈ s, log (M i)) - ∑ i ∈ s, log (P i) ∧
    log H ≤ log X/2+log K ∧ log H ≤ log h+log K ∧
    ∀ i ∈ s, log (P i) ≤ log K+(log X/2+log K-log Y)/2 := by
  have x : 0 < X := by linarith [A.x]
  have T := A.layer
  have k := T.kpos
  have m := prod_pos T.posM
  have p := prod_pos T.posP
  have w := log_le_log m A.prod
  have d := log_le_log T.posH A.height
  have b := log_le_log T.posH A.band
  have a := T.singleLogs (by positivity) A.single
  rw [log_prod (fun i hi => (T.posM i hi).ne'), log_mul x.ne' k.ne'] at w
  rw [log_mul (by positivity) k.ne', log_rpow x] at d a
  rw [log_mul A.f.ne' k.ne'] at b
  refine ⟨w, ?_, by linarith, b, fun i hi => by linarith [a i hi]⟩
  rw [A.identity, log_div (by positivity) (by positivity), log_pow, log_mul m.ne' p.ne',
      log_prod (fun i hi => (T.posM i hi).ne'), log_prod (fun i hi => (T.posP i hi).ne')]
  push_cast
  ring

theorem Scales.low (A : Scales s P M H Y R K X U h) {c : ℝ}
    (low : h < X^c → ∀ i ∈ s, P i ≤ K * √((X^c*K)/Y)) :
    log h < c*log X → ∀ i ∈ s, log (P i) ≤ log K+(c*log X+log K-log Y)/2 := by
  have x : 0 < X := by linarith [A.x]
  have k := A.layer.kpos
  intro a
  have lt : h < X^c := by rwa [← log_lt_log_iff A.f (by positivity), log_rpow x]
  have h' := A.layer.singleLogs (by positivity) (low lt)
  rwa [log_mul (by positivity) k.ne', log_rpow x] at h'

variable [DecidableEq ι]

/-- Strengthened manuscript, for each fixed θ below 1/2. -/
theorem improvedPowers (A : Scales s P M H Y R K X U h)
    (θlt : θ < ν) (νlt : ν < 1/2)
    (low : h < X^(2/5:ℝ) → ∀ i ∈ s, P i ≤ K * √((X^(2/5:ℝ)*K)/Y))
    (mid : X^(2/5:ℝ) ≤ h → ∀ i ∈ s, P i ≤ K * √(H/Y))
    (margin : 12*log K ≤ (ν-θ)*log X)
    (gap : 20*log K ≤ (1-2*ν)*log X) (loss : 4*log K ≤ 3*log X/64) :
    θ < (ν+θ)/2 ∧ 0 < min (3/64) (1-2*ν)/2 ∧
      saving s P R h U X θ ν (min (3/64) (1-2*ν)/2) := by
  obtain ⟨w,u,d,b,a⟩ := A.logs
  have xp : 0 < X := by linarith [A.x]
  have x := log_pos A.x
  refine ⟨by linarith, half_pos (lt_min (by norm_num) (by linarith)), ?_⟩
  refine realise A.layer.posP A.layer.rpos A.f A.u xp
    (b := min (3*log X/64) (log X-2*(ν*log X))/2) margin ?_ ?_
  · rcases le_total (3/64:ℝ) (1-2*ν) with r|r
    · rw [min_eq_left r, min_eq_left (by nlinarith : 3*log X/64 ≤ log X-2*(ν*log X))]
      linarith
    · rw [min_eq_right r, min_eq_right (by nlinarith : log X-2*(ν*log X) ≤ 3*log X/64)]
      linarith
  refine improvedSplit A.layer.toTests w u d b a ?_ ?_ (by linarith) loss
  · intro l i hi; linarith only [A.low low (by linarith only [l]) i hi]
  · intro t
    have ht : X^(2/5:ℝ) ≤ h := by
      rw [← log_le_log_iff (by positivity) A.f, log_rpow xp]; linarith
    exact A.layer.singleLogs A.layer.posH (mid ht)

end

section
open Real
open scoped Classical

/-! ### FromMoments -/

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)}
  {ι : Type*} {s : Finset ι} {v m : ι → ℝ} {d : ι → Sample q → ℂ}
  {K X h θ ν : ℝ}

/-- The analytic fourth moment needed on a layer after removing exceptional terms. -/
def Fourth (W : Finset (Sample q)) (s : Finset ι) (m : ι → ℝ) (d : ι → Sample q → ℂ)
    (K G : ℝ) : Prop :=
  ∀ i ∈ s, (∑ z ∈ W, ‖d i z‖^4) ≤ K^2 * m i^2 * G

/-- The box contains a family of polynomial witnesses and actual individual
    factors. Its moment bounds are inputs, separate from the subproduct tests. -/
structure Box (s : Finset ι) (v m : ι → ℝ) (d : ι → Sample q → ℂ)
    (W : Finset (Sample q)) (J : ℕ) (K X h : ℝ) where
  family : Family s v m W J K
  large : ∀ i ∈ s, ∀ z ∈ W, v i ≤ ‖d i z‖
  scale : 1 < X
  pos : 0 < h
  prod : (∏ i ∈ s, m i) ≤ X*K
  height : (q:ℝ)*J ≤ X^(1/2:ℝ)*K
  band : (q:ℝ)*J ≤ h*K
  fourth : Fourth W s m d K (X^(1/2:ℝ)*K)

theorem Box.single (B : Box s v m d W J K X h) {G : ℝ} (hg : 0 < G)
    (hm : Fourth W s m d K G) :
    ∀ i ∈ s, v i^2 / m i ≤ K * √(G/W.card) := by
  intro i hi
  have y : 0 < (W.card : ℝ) := by exact_mod_cast B.family.hn.card_pos
  have k := B.family.layer.kpos
  have a := B.family.posM i hi
  have b := B.family.posV i hi
  have h4 : (W.card:ℝ)*v i^4 ≤ K^2*m i^2*G := by
    calc
      _ = ∑ _z ∈ W, v i^4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun z hz => pow_le_pow_left₀ b.le (B.large i hi z hz) _
      _ ≤ _ := hm i hi
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by positivity)]
  field_simp
  linarith

theorem Box.scales (B : Box s v m d W J K X h) :
    Scales s (fun i => v i^2 / m i) m ((q:ℝ)*J) W.card (radius W) K X
      (X^2/(∏ i ∈ s, v i)^2) h := by
  have p := B.family.posV
  have mp := prod_pos B.family.posM
  have vp := prod_pos p
  have x : 0 < X := by linarith [B.scale]
  have k := B.family.layer.kpos
  refine ⟨B.family.layer, B.scale, by positivity, B.pos, B.prod, ?_, B.height,
    B.band, B.single (by positivity) B.fourth⟩
  rw [prod_div_distrib, prod_pow, mul_div_cancel₀ _ mp.ne']

theorem Box.improved (B : Box s v m d W J K X h)
    (θlt : θ < ν) (νlt : ν < 1/2)
    (low : h < X^(2/5:ℝ) → Fourth W s m d K (X^(2/5:ℝ)*K))
    (mid : X^(2/5:ℝ) ≤ h → Fourth W s m d K ((q:ℝ)*J))
    (margin : 12*log K ≤ (ν-θ)*log X)
    (gap : 20*log K ≤ (1-2*ν)*log X) (loss : 4*log K ≤ 3*log X/64) :
    θ < (ν+θ)/2 ∧ 0 < min (3/64) (1-2*ν)/2 ∧
      saving s (fun i => v i^2/m i) (radius W) h (X^2/(∏ i ∈ s, v i)^2)
        X θ ν (min (3/64) (1-2*ν)/2) := by
  have x : 0 < X := by linarith [B.scale]
  have k := B.family.layer.kpos
  exact improvedPowers B.scales θlt νlt (fun a => B.single (by positivity) (low a))
    (fun a => B.single B.family.layer.posH (mid a)) margin gap loss

end

end GoldbachReview
end
