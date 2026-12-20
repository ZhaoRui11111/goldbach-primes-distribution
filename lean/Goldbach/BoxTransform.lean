import WeightedBoxes

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open MeasureTheory

open Filter
open scoped ArithmeticFunction.zeta

variable {s : Finset ℕ} {k : ℕ → ℕ} {f : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {X η : ℝ} {n L U r : ℕ}

variable {q N : ℕ}


def sampleTransform (N : ℕ) (z : Sample q) := weightedSum N (fun m => phase q m z)

lemma divisor_rectangle (hn : n ∈ Icc 1 N) :
    ((Icc 1 N ×ˢ Icc 1 N).filter fun v => factorPair v ≤ N).filter
      (fun v => factorPair v = n) = n.divisorsAntidiagonal := by
  apply Finset.ext
  rintro ⟨a,b⟩
  obtain ⟨l,u⟩ := mem_Icc.mp hn
  constructor
  · intro h
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp h).2,by omega⟩
  intro h
  have e : a*b = n := (Nat.mem_divisorsAntidiagonal.mp h).1
  have a1 : 1 ≤ a := Nat.pos_of_ne_zero (by intro h; simp [h] at e; omega)
  have b1 : 1 ≤ b := Nat.pos_of_ne_zero (by intro h; simp [h] at e; omega)
  have ha := Nat.le_mul_of_pos_right a b1
  have hb := Nat.le_mul_of_pos_left b a1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨a1,ha.trans (e.le.trans u)⟩, mem_Icc.mpr ⟨b1,hb.trans (e.le.trans u)⟩⟩,
    e.le.trans u⟩,e⟩

lemma sample_mul (a b : ArithmeticFunction ℝ) (z : Sample q)
    (fits : ∀ i j : ℕ, a i ≠ 0 → b j ≠ 0 → i*j ≤ N) :
    sampleTransform N z (a*b) = sampleTransform N z a * sampleTransform N z b := by
  let D := Icc 1 N
  let R := (D ×ˢ D).filter fun v => factorPair v ≤ N
  let g (v : ℕ × ℕ) := (a v.1:ℂ) * phase q v.1 z * ((b v.2:ℂ) * phase q v.2 z)
  have m : ∀ v ∈ R, factorPair v ∈ D := by
    intro v hv
    obtain ⟨p,h⟩ := mem_filter.mp hv
    obtain ⟨u,w⟩ := mem_product.mp p
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp u).1 (mem_Icc.mp w).1,h⟩
  change (∑ n ∈ D, ((a*b) n:ℂ) * phase q n z) =
    (∑ n ∈ D, (a n:ℂ)*phase q n z) * ∑ n ∈ D, (b n:ℂ)*phase q n z
  rw [sum_mul_sum,← sum_product']
  change _ = ∑ v ∈ D ×ˢ D, g v
  have eq : (∑ v ∈ R, g v) = ∑ v ∈ D ×ˢ D, g v := by
    refine sum_filter_of_ne fun v _ h => fits _ _ ?_ ?_
    · intro e
      simp [g,e] at h
    · intro e
      simp [g,e] at h
  rw [← eq,← sum_fiberwise_of_maps_to m]
  refine sum_congr rfl fun n hn => ?_
  rw [show (R.filter fun v => factorPair v = n) = n.divisorsAntidiagonal from
    divisor_rectangle hn,ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨e,p⟩ := Nat.mem_divisorsAntidiagonal.mp hv
  have i : 0 < v.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (show v.1*v.2 ≠ 0 by rw [e]; exact p))
  have j : 0 < v.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (show v.1*v.2 ≠ 0 by rw [e]; exact p))
  rw [← e,phase_mul i j,Complex.ofReal_mul]
  unfold g
  ring

lemma sample_piece (a : ArithmeticFunction ℝ) (j : ℕ) (c : Cutoff) (z : Sample q)
    (h : (2:ℝ)*2^j ≤ N) :
    sampleTransform N z (c.piece a j) = (c.packet a j).eval z := by
  have t : 2*2^j ≤ N := by exact_mod_cast h
  have sub : (c.packet a j).I ⊆ Icc 1 N :=
    fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,
      (mem_Icc.mp (mem_filter.mp hn).1).2.trans t⟩
  unfold sampleTransform Poly.eval
  rw [weightedSum_apply]
  symm
  refine sum_subset_zero_on_sdiff sub ?_ (fun n _ => rfl)
  intro n hn
  have e := c.packet_exact a j n
  rw [ite_eq_right (mem_sdiff.mp hn).2] at e
  rw [← e,zero_mul]

def boxCap (s : Finset ℕ) (k : ℕ → ℕ) := (2:ℝ)^s.card * volumeScale s k

lemma cap_ge (s : Finset ℕ) (k : ℕ → ℕ) : 1 ≤ boxCap s k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (volume_one _ _)

lemma cap_insert {i : ℕ} (hi : i ∉ s) (k : ℕ → ℕ) :
    boxCap (insert i s) k = 2*2^(k i)*boxCap s k := by
  unfold boxCap volumeScale lengths
  rw [prod_insert hi,card_insert_of_notMem hi,pow_succ]
  ring

theorem box_transform (z : Sample q) (h : boxCap s k ≤ N) :
    sampleTransform N z (boxArith s k f c) = ∏ i ∈ s, (packets c f k i).eval z := by
  induction s using Finset.induction_on with
  | empty =>
    have n1 : 1 ≤ N := by exact_mod_cast ((cap_ge _ _).trans h)
    rw [sampleTransform,weightedSum_apply,boxArith,prod_empty,prod_empty,
      sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,n1⟩)]
    · simp [phase_one]
    · intro n _ ne
      simp [ne]
  | @insert i s hi ih =>
    rw [cap_insert hi] at h
    have lo : 1 ≤ 2*(2:ℝ)^(k i) := one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by norm_num))
    have p := cap_ge s k
    have hu := (le_mul_of_one_le_right (by linarith) p).trans h
    have hv := (le_mul_of_one_le_left (by linarith) lo).trans h
    rw [prod_insert hi,show boxArith (insert i s) k f c =
      c.piece (f i) (k i)*boxArith s k f c from prod_insert hi]
    have fits : ∀ a b : ℕ, c.piece (f i) (k i) a ≠ 0 → boxArith s k f c b ≠ 0 → a*b ≤ N := by
      intro a b ha hb
      have t := (c.support (j:=k i) (n:=a) (left_ne_zero_of_mul
        (show c.weight (k i) a * f i a ≠ 0 from ha))).2
      have g := mul_le_mul t (box_support hb).2 (Nat.cast_nonneg b) (by positivity)
      exact_mod_cast g.trans h
    rw [sample_mul _ _ _ fits,sample_piece (f i) (k i) c z hu,ih hv]
    rfl

end
end GoldbachReview
