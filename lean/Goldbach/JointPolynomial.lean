import Hybrid
import RealBounds
import Selection

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview

open scoped ComplexConjugate Classical
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions
noncomputable section

variable {q : ℕ} [NeZero q]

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
end GoldbachReview
