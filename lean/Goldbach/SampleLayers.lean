import LevelIndex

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
  {c : Cutoff} {X η F B A h δ : ℝ} {n L U r : ℕ}

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)} {v : ℕ → ℝ}


def keyOf (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X : ℝ) (z : Sample q) : Indices s :=
  fun i _ => levelOf X ‖(packets c f k i).eval z‖

def threshold {s : Finset ℕ} (X : ℝ) (u : Indices s) (i : ℕ) :=
  levelBase X (extendIndex u i)

def goodWindow (q J : ℕ) [NeZero q] (s : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g) (X : ℝ) :=
  retained s k f hc (significant q J s k f c X)

def sampleLayer (q J : ℕ) [NeZero q] (s : Finset ℕ) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g) (X : ℝ) (u : Indices s) :=
  (goodWindow q J s k f hc X).filter fun z => keyOf s k f c X z = u

lemma layer_count (hs : s.card ≤ 10) (x : 1 < X) :
    ((indexSet s (lastLevel X)).card:ℝ) ≤ (300*(1+log X))^10 := by
  rw [indexSet_card]
  push_cast
  exact (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ lastLevel X + 1) hs).trans
    (pow_le_pow_left₀ (by positivity) (lastLevel_bound x) _)

variable {hc : ContDiff ℝ ∞ c.g}

lemma layer_disjoint {u t : Indices s} (ne : u ≠ t) :
    Disjoint (sampleLayer q J s k f hc X u) (sampleLayer q J s k f hc X t) :=
  disjoint_left.mpr fun _ x y => ne ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)

lemma key_valid (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    {z : Sample q} (hz : z ∈ goodWindow q J s k f hc X) :
    keyOf s k f c X z ∈ indexSet s (lastLevel X) := by
  refine mem_pi.mpr fun i hi => mem_range.mpr (Nat.lt_succ_of_le ?_)
  obtain ⟨p,t⟩ := scaled_factor_range r a (mem_filter.mp hz).1 hi
  exact (levelOf_range (by linarith [a.scale]) p t).1

theorem layer_partition (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    {D : Type*} [AddCommMonoid D] (g : Sample q → D) :
    (∑ u ∈ indexSet s (lastLevel X), ∑ z ∈ sampleLayer q J s k f hc X u, g z) =
      ∑ z ∈ goodWindow q J s k f hc X, g z :=
  sum_fiberwise_of_maps_to (g:=keyOf s k f c X) (fun _ hz => key_valid r a hz) g

lemma sample_range (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    {u : Indices s} {z : Sample q} (hz : z ∈ sampleLayer q J s k f hc X u)
    {i : ℕ} (hi : i ∈ s) :
    threshold X u i ≤ ‖(packets c f k i).eval z‖ ∧
      ‖(packets c f k i).eval z‖ < 2*threshold X u i := by
  obtain ⟨m,e⟩ := mem_filter.mp hz
  obtain ⟨p,t⟩ := scaled_factor_range r a (mem_filter.mp m).1 hi
  rw [← e,threshold,extendIndex,dite_eq_left hi]
  exact (levelOf_range (by linarith [a.scale]) p t).2

theorem makeLayer (r : PrimeLayer s v k f c W J X A h) (a : Allowance X A)
    {u : Indices s} (ne : (sampleLayer q J s k f hc X u).Nonempty) :
    PrimeLayer s (threshold X u) k f c (sampleLayer q J s k f hc X u) J X A h := by
  have xp : 0 < X := by linarith [a.scale]
  refine ⟨r.small,r.kind,ne,r.j1,?_,?_,?_,r.prod,r.height,r.pos,r.bandLo,r.bandHi⟩
  · intro z hz
    exact (significant_iff.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
  · intro i _
    unfold threshold levelBase
    positivity
  · exact fun _ hi _ hz => (sample_range r a hz hi).1

end
end GoldbachReview
