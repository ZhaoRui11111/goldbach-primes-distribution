import BlockDuality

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


variable {J L N : ℕ} {D : ℝ} {W : Finset SourcePoint}

lemma interval_support (lp : 0 < L) (ln : L ≤ N) (width : log N-log L ≤ 16) :
    Support 1 (Icc L N) N := by
  have p : 0 < (L:ℝ) := by positivity
  have np : 0 < N := by omega
  refine ⟨by positivity,fun n hn => ⟨lp.trans_le (mem_Icc.mp hn).1,
    Nat.cast_le.mpr (mem_Icc.mp hn).2,Nat.coprime_one_right _⟩,?_⟩
  have logs (n : ℕ) (hn : n ∈ Icc L N) :
      0 < (n:ℝ) ∧ log L ≤ log n ∧ log n ≤ log N := by
    have a := Nat.cast_le (α:=ℝ) |>.mpr (mem_Icc.mp hn).1
    exact ⟨p.trans_le a,log_le_log p a,log_le_log (p.trans_le a)
      (Nat.cast_le.mpr (mem_Icc.mp hn).2)⟩
  intro n hn m hm
  obtain ⟨u,v,z⟩ := logs n hn
  obtain ⟨r,t,y⟩ := logs m hm
  rw [log_div u.ne' r.ne']
  exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩

def atHeight (x : SourcePoint) : Sample 1 := (0,x.2)

lemma source_diagonal (b : SourceBox W J D) (u : Support 1 (Icc L N) N)
    (s : Source) :
    Sampling (Icc L N) sourcePhase (W.filter fun z => z.1 = s) (2*J+1+32*(N:ℝ)) := by
  intro c
  let V := W.filter fun z => z.1 = s
  let T := V.image atHeight
  let g (z : Sample 1) := c (s,z.2)
  have lift (z : SourcePoint) (hz : z ∈ V) : (s,(atHeight z).2) = z :=
    Prod.ext (mem_filter.mp hz).2.symm rfl
  have inj : Set.InjOn atHeight (↑V) := by
    intro y hy z hz eq
    exact (lift _ hy).symm.trans ((congrArg (fun t : Sample 1 => (s,t.2)) eq).trans (lift _ hz))
  have height : Heights T J := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    have h := _root_.abs_le.mp (b.height z (mem_filter.mp hz).1)
    change -(J:ℤ) ≤ z.2 ∧ z.2 ≤ J
    exact_mod_cast h
  have m := mixedSampling (Icc L N) (fun n : ℕ => (n : ZMod 1))
    (fun n => log (n:ℝ)/32) height u.spaced g
  have e₁ : (∑ z ∈ T, ‖g z‖^2) = ∑ z ∈ V, ‖c z‖^2 := by
    unfold T
    rw [sum_image inj]
    exact sum_congr rfl fun z hz => by unfold g; rw [lift _ hz]
  rw [e₁,inv_inv,Nat.totient_one,Nat.cast_one,mul_one,div_one,← add_assoc] at m
  refine le_trans (sum_le_sum ?_) m
  intro n _
  have e₂ : (∑ z ∈ V, c z * sourcePhase n z) =
      originValue s n * ∑ z ∈ T, g z * wave (n:ZMod 1) (log n/32) z := by
    unfold T
    rw [sum_image inj,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have h₁ : ch (atHeight z) (n:ZMod 1) = 1 := by
      rw [Subsingleton.elim (n:ZMod 1) 1,map_one]
    have h₂ : z.1 = s := (mem_filter.mp hz).2
    have h₃ : g (atHeight z) = c z := congrArg c (lift _ hz)
    rw [h₃,wave,h₁,sourcePhase,h₂]
    change _ = originValue s n * (c z * (1 * e (log n/32*z.2)))
    ring
  rw [e₂,norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (s.2.norm_le_one _)) 2

def sparseCost (N J : ℕ) (D : ℝ) (W : Finset SourcePoint) :=
  2*(J:ℝ)+1+32*N+W.card*(288*D*J*log (2*D))

theorem sparse_sieve (b : SourceBox W J D) (lp : 0 < L) (ln : L ≤ N)
    (width : log N-log L ≤ 16) (a : ℕ → ℂ) :
    (∑ z ∈ W, ‖∑ n ∈ Icc L N, a n * sourcePhase n z‖^2) ≤
      sparseCost N J D W * ∑ n ∈ Icc L N, ‖a n‖^2 := by
  have u := interval_support lp ln width
  have dp := b.d1
  have lg := log_nonneg (by linarith : 1 ≤ 2*D)
  apply transposeSampling (by unfold sparseCost; positivity)
  refine block_sampling (g:=Prod.fst) (by positivity) ?_ (fun _ hx _ hy => off_block b lp ln width hx hy)
  intro s _
  convert source_diagonal b u s using 1
  ext z
  simp

end
end GoldbachReview
