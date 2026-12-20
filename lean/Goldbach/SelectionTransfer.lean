import SelectedGroups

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
end GoldbachReview
