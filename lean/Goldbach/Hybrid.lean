import Ratios
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.SieveMethods.LargeSieve

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
open scoped ComplexConjugate Pointwise Classical
noncomputable section

variable {q : ℕ} [NeZero q]
abbrev Sample (q : ℕ) := Additive (DirichletCharacter ℂ q) × ℤ


def ch (z : Sample q) : DirichletCharacter ℂ q := z.1.toMul

def wave (u : ZMod q) (x : ℝ) (z : Sample q) : ℂ :=
  ch z u * e (x*z.2)

omit [NeZero q] in
lemma wave_add (u : ZMod q) (x : ℝ) (a b : Sample q) :
    wave u x (a+b) = wave u x a * wave u x b := by
  have he : ch (a+b) = ch a * ch b := rfl
  simp only [wave, he, MulChar.mul_apply, Prod.snd_add, Int.cast_add, mul_add, e_add]
  ring

omit [NeZero q] in
lemma wave_triple (u : ZMod q) (x : ℝ) (a b d : Sample q) :
    wave u x (a+b-d) = wave u x a * wave u x b * conj (wave u x d) := by
  rw [sub_eq_add_neg, wave_add, wave_add]
  have he : ch (-d) = (ch d)⁻¹ := rfl
  simp only [wave, he, Prod.snd_neg, Int.cast_neg, mul_neg, e_neg, ← star_char_apply,
    Complex.star_def, map_mul]

/-- Orthogonality for a sparse character list at any one height. -/
lemma orthogonal (W : Finset (Sample q)) (c : Sample q → ℂ)
    (inj : Set.InjOn ch (W : Set (Sample q))) :
    (∑ u : ZMod q, ‖∑ z ∈ W, c z * ch z u‖^2) =
      (q.totient : ℝ) * ∑ z ∈ W, ‖c z‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [sum_comm]
  have pe (w : Sample q) :
      (∑ u : ZMod q, c z * ch z u * (conj (c w) * conj (ch w u))) =
        c z * conj (c w) * (if ch z = ch w then (q.totient : ℂ) else 0) := by
    rw [← sum_zmod_mul_conj_eq (ch z) (ch w), mul_sum]
    apply sum_congr rfl
    intro u _
    rw [Complex.star_def]
    ring
  simp_rw [pe]
  rw [sum_eq_single z]
  · simp only [ite_true]; ring
  · intro w hw ne
    simp [show ch z ≠ ch w from fun h => ne (inj hw hz h.symm)]
  · exact fun h => False.elim (h hz)

def slot (J : ℕ) (z : Sample q) : ℕ := (z.2 + (J : ℤ) + 1).toNat

def Heights (W : Finset (Sample q)) (J : ℕ) : Prop :=
  ∀ z ∈ W, -(J : ℤ) ≤ z.2 ∧ z.2 ≤ J

omit [NeZero q] in
lemma Heights.range {W : Finset (Sample q)} {J : ℕ} (hw : Heights W J) :
    ∀ z ∈ W, slot J z ∈ Ioc 0 (2*J+1) := by
  intro z hz
  have h := hw z hz
  rw [mem_Ioc]
  unfold slot
  omega

omit [NeZero q] in
lemma Heights.double {W : Finset (Sample q)} {J : ℕ} (hw : Heights W J) :
    Heights (W+W) (2*J) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  have h₁ := hw a ha
  have h₂ := hw b hb
  rw [Prod.snd_add]
  omega

def coeff (W : Finset (Sample q)) (J : ℕ) (c : Sample q → ℂ) (u : ZMod q) (n : ℕ) : ℂ :=
  ∑ z ∈ W with slot J z = n, c z * ch z u

lemma coefficientMass {W : Finset (Sample q)} {J : ℕ} (hw : Heights W J)
    (c : Sample q → ℂ) :
    (∑ u : ZMod q, ∑ n ∈ Ioc 0 (2*J+1), ‖coeff W J c u n‖^2) =
      (q.totient : ℝ) * ∑ z ∈ W, ‖c z‖^2 := by
  rw [sum_comm, ← sum_fiberwise_of_maps_to hw.range (fun z => ‖c z‖^2), mul_sum]
  refine sum_congr rfl fun n _ => orthogonal _ c ?_
  intro a ha b hb eq
  obtain ⟨ha',ea⟩ := mem_filter.mp ha
  obtain ⟨hb',eb⟩ := mem_filter.mp hb
  have h₁ := hw a ha'
  have h₂ := hw b hb'
  have ab : a.1 = b.1 := congrArg Additive.ofMul eq
  unfold slot at ea eb
  exact Prod.ext ab (by omega)

omit [NeZero q] in
lemma heightShift {W : Finset (Sample q)} {J : ℕ} (hw : Heights W J)
    (c : Sample q → ℂ) (u : ZMod q) (x : ℝ) :
    ‖trigPoly (coeff W J c u) 0 (2*J+1) x‖ =
    ‖∑ z ∈ W, c z * wave u x z‖ := by
  have eq : trigPoly (coeff W J c u) 0 (2*J+1) x =
      (∑ z ∈ W, c z * wave u x z) * e (x*((J:ℝ)+1)) := by
    unfold trigPoly coeff
    rw [zero_add, sum_mul, ← sum_fiberwise_of_maps_to hw.range]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_mul]
    apply sum_congr rfl
    intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    have hi := hw z hz'
    unfold slot at he
    have hcast : (n : ℤ) = z.2 + J + 1 := by omega
    have hn : (n : ℝ) = (z.2 : ℝ) + ((J : ℝ) + 1) := by
      rw [← Int.cast_natCast, hcast]
      push_cast
      ring
    rw [hn, mul_add, e_add, wave]
    ring
  rw [eq, norm_mul, norm_e, mul_one]

variable {α : Type*}
theorem mixedSampling (I : Finset α) (u : α → ZMod q) (x : α → ℝ)
    {W : Finset (Sample q)} {J : ℕ} (hw : Heights W J)
    {δ : ℝ} (spacing : ∀ r, WellSpacedModOne (I.filter fun i => u i = r) x δ) :
    Sampling I (fun i => wave (u i) (x i)) W
      ((2*J + δ⁻¹) * (q.totient : ℝ)) := by
  intro c
  rw [← sum_fiberwise I u, mul_assoc, ← coefficientMass hw, mul_sum]
  apply sum_le_sum
  intro r _
  have h := analytic_large_sieve _ x (spacing r) (coeff W J c r) 0
    (show 1 ≤ 2*J+1 by omega)
  rw [zero_add] at h
  push_cast at h
  rw [add_sub_cancel_right] at h
  convert h using 1
  refine sum_congr rfl fun i hi => ?_
  simp only [heightShift hw, (mem_filter.mp hi).2]

def sep (q : ℕ) (D : ℝ) : ℝ := (1 + 32*D^2/q)⁻¹

def angle (z : ℕ × ℕ) : ℝ := Real.log ((z.1 : ℝ)/z.2)/32

/-- A ratio block on one interval shorter than half a period. -/
structure RatioData (I : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ZMod q) (D : ℝ) : Prop where
  pos : 0 < D
  bounds : ∀ z ∈ I, 0 < z.1 ∧ 0 < z.2 ∧ (z.1 : ℝ) ≤ D ∧ (z.2 : ℝ) ≤ D
  reduced : ∀ z ∈ I, z.1.Coprime z.2
  residue : ∀ z ∈ I, (z.1 : ZMod q) = u z * (z.2 : ZMod q)
  narrow : ∀ z ∈ I, ∀ w ∈ I, |angle z - angle w| ≤ 1/2

variable {I : Finset (ℕ × ℕ)} {u : ℕ × ℕ → ZMod q} {D : ℝ}

omit [NeZero q] in
lemma RatioData.count (d : RatioData I u D) : (I.card : ℝ) ≤ D^2 := by
  have h : I ⊆ Ioc 0 ⌊D⌋₊ ×ˢ Ioc 0 ⌊D⌋₊ := by
    intro z hz
    obtain ⟨a,b,c,e'⟩ := d.bounds z hz
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨a,Nat.le_floor c⟩,mem_Ioc.mpr ⟨b,Nat.le_floor e'⟩⟩
  have hc := card_le_card h
  rw [card_product,Nat.card_Ioc,Nat.sub_zero,← sq] at hc
  exact (show (I.card : ℝ) ≤ (⌊D⌋₊ : ℝ)^2 by exact_mod_cast hc).trans
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le d.pos.le) _)

omit [NeZero q] in
lemma RatioData.distinct (d : RatioData I u D) {z w : ℕ × ℕ}
    (hz : z ∈ I) (hw : w ∈ I) (ne : z ≠ w) :
    z.1*w.2 ≠ w.1*z.2 := by
  intro h
  have eq := reducedCopy (d.bounds w hw).1 (d.reduced w hw)
    (n := z.1) (m := z.2) (h.trans (Nat.mul_comm _ _))
  have eq' := reducedCopy (d.bounds z hz).1 (d.reduced z hz)
    (n := w.1) (m := w.2) (h.symm.trans (Nat.mul_comm _ _))
  have a := Nat.le_of_dvd (d.bounds z hz).1 (show w.1 ∣ z.1 from ⟨_,eq.1⟩)
  have b := Nat.le_of_dvd (d.bounds w hw).1 (show z.1 ∣ w.1 from ⟨_,eq'.1⟩)
  have ab := le_antisymm b a
  rw [← ab] at h
  exact ne (Prod.ext ab (Nat.eq_of_mul_eq_mul_left (d.bounds z hz).1 h.symm))

lemma RatioData.directed (d : RatioData I u D) {z w : ℕ × ℕ}
    (hz : z ∈ I) (hw : w ∈ I) (same : u z = u w)
    (gt : w.1*z.2 < z.1*w.2) : sep q D ≤ angle z - angle w := by
  have modEq : ((z.1*w.2 : ℕ) : ZMod q) = ((w.1*z.2 : ℕ) : ZMod q) := by
    rw [Nat.cast_mul, Nat.cast_mul, d.residue z hz, d.residue w hw, same]
    ring
  have dvd : q ∣ z.1*w.2 - w.1*z.2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub gt.le, modEq, sub_self]
  have cross : (q : ℝ) ≤ (z.1 : ℝ)*w.2 - (w.1 : ℝ)*z.2 := by
    have h := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) dvd
    have h' : q + w.1*z.2 ≤ z.1*w.2 := by omega
    rw [le_sub_iff_add_le]
    exact_mod_cast h'
  obtain ⟨a,b,c,_⟩ := d.bounds z hz
  obtain ⟨a',b',_,e'⟩ := d.bounds w hw
  have qp : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have dp := d.pos
  apply le_trans _ (logGap (by exact_mod_cast a) (by exact_mod_cast b)
    (by exact_mod_cast a') (by exact_mod_cast b') qp c e' cross)
  unfold sep
  field_simp
  linarith

theorem RatioData.spaced (d : RatioData I u D) (r : ZMod q) :
    WellSpacedModOne (I.filter (fun i => u i = r)) angle (sep q D) := by
  have qp : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have dp := d.pos
  refine ⟨by unfold sep; positivity, ?_, ?_⟩
  · unfold sep
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  intro z hz w hw ne
  obtain ⟨hz',ez⟩ := mem_filter.mp hz
  obtain ⟨hw',ew⟩ := mem_filter.mp hw
  rw [distToInt_eq_abs_of_abs_le_half (d.narrow z hz' w hw')]
  rcases lt_or_gt_of_ne (d.distinct hz' hw' ne) with h|h
  · rw [abs_sub_comm]
    exact (d.directed hw' hz' (ew.trans ez.symm) h).trans (le_abs_self _)
  · exact (d.directed hz' hw' (ez.trans ew.symm) h).trans (le_abs_self _)

/-- This combines arithmetic spacing, character orthogonality and the
    one-dimensional large sieve into the concrete sampling bound in (14). -/
theorem RatioData.sample {J N : ℕ} {W : Finset (Sample q)}
    (d : RatioData I u D) (hj : 1 ≤ J) (hn : N ≤ 2*J) (hw : Heights W N) :
    Sampling I (fun i => wave (u i) (angle i)) W
      (32*((q : ℝ)*J+D^2)) := by
  intro c
  refine (mixedSampling I u angle hw d.spaced c).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have qp : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have j1 : (1 : ℝ) ≤ J := by exact_mod_cast hj
  have hN : (N : ℝ) ≤ 2*J := by exact_mod_cast hn
  unfold sep
  rw [inv_inv]
  have tq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  calc
    _ ≤ (2*(N:ℝ)+(1+32*D^2/q))*q := by gcongr
    _ = (2*(N:ℝ)+1)*q + 32*D^2 := by field_simp; ring
    _ ≤ _ := by nlinarith

theorem RatioData.block {J : ℕ} {W : Finset (Sample q)}
    (d : RatioData I u D) (hj : 1 ≤ J) (hw : Heights W J) :
    Block W I (fun i => wave (u i) (angle i)) D ((q:ℝ)*J) 32 := by
  refine ⟨d.pos,d.count,?_,fun _ _ => wave_add _ _,
    d.sample hj (by omega) hw, d.sample hj le_rfl hw.double⟩
  intro i _ a _
  simp only [wave, norm_mul, norm_e, mul_one]
  exact norm_char_le_one _ _

/-- Both estimates of (14), on a single half-period with no sampling
    assumption remaining. The height variable is the actual integer j. -/
theorem ratioMoments {J : ℕ} {W : Finset (Sample q)}
    (d : RatioData I u D) (hj : 1 ≤ J) (hw : Heights W J) :
    (∑ i ∈ I, ‖∑ a ∈ W, wave (u i) (angle i) a‖^2) ≤
        32*((q : ℝ)*J+D^2)*W.card ∧
    (∑ i ∈ I, ‖∑ a ∈ W, wave (u i) (angle i) a‖^4) ≤
        32*((q : ℝ)*J+D^2)*W.addEnergy W := by
  have b := d.block hj hw
  exact ⟨secondMoment b.one, fourthMoment b.two b.mul⟩

end
end GoldbachReview
