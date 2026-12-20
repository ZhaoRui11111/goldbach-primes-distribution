import CommonInterval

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


variable {Q J : ℕ} {W : Finset SourcePoint} {D C : ℝ}

def conductorWindow (Q J : ℕ) : Finset SourcePoint :=
  ((Icc 1 Q).sigma fun q =>
    (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)) ×ˢ
    Icc (-(J:ℤ)) J

lemma conductor_mem {z : SourcePoint} :
    z ∈ conductorWindow Q J ↔
      (1 ≤ z.1.1 ∧ z.1.1 ≤ Q) ∧ z.1.2.IsPrimitive ∧ -(J:ℤ) ≤ z.2 ∧ z.2 ≤ J := by
  simp only [conductorWindow,mem_product,mem_sigma,mem_filter,mem_univ,true_and,
    mem_Icc,and_assoc]

theorem conductor_count (Q J : ℕ) : (conductorWindow Q J).card ≤ Q^2*(2*J+1) := by
  rw [conductorWindow,card_product,card_sigma,Int.card_Icc]
  have k : ((J:ℤ)+1 - -J).toNat = 2*J+1 := by omega
  rw [k]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, Q := by
      refine sum_le_sum fun q hq => ?_
      let : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
      refine (card_filter_le ..).trans ?_
      rw [card_univ,← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (Nat.totient_le q).trans (mem_Icc.mp hq).2
    _ = Q^2 := by simp [sq,Nat.card_Icc]

def sieveConst : ℝ := 8*π^3*(1+(10*log 2)^2)

lemma sieveConst_pos : 0 < sieveConst := by unfold sieveConst; positivity

theorem conductor_window_bound (hs : s.card ≤ 10) (k : ℕ → ℕ)
    (f : ℕ → ArithmeticFunction ℝ) (c : Cutoff) (Q : ℕ) (hj : 1 ≤ J) :
    (∑ z ∈ conductorWindow Q J, ‖sourceEval s k f c z‖^2) ≤
      sieveConst*((lastIndex s k:ℝ)+Q^2*(J:ℝ)) *
        lineMass (commonCoeffs s k f c) (lastIndex s k) := by
  rw [conductorWindow,sum_product,sum_sigma]
  exact common_box_sieve hs k f c Q hj (Nat.le_ceil _)

lemma SourceBox.subset (b : SourceBox W J D) : W ⊆ conductorWindow ⌊2*D⌋₊ J := by
  intro z hz
  obtain ⟨a,p,r⟩ := b.valid z hz
  have u := _root_.abs_le.mp (b.height z hz)
  exact conductor_mem.mpr ⟨⟨a,Nat.le_floor p⟩,r,by exact_mod_cast u⟩

def jointCost (N J : ℕ) (D : ℝ) (W : Finset SourcePoint) :=
  min (sieveConst*((N:ℝ)+(2*D)^2*J)) (sparseCost N J D W)

theorem two_sieves (b : SourceBox W J D)
    (p : Factors 1 s (packets c f k) (lengths k) C) {t : Finset ℕ} (sub : t ⊆ s) :
    (∑ z ∈ W, ‖sourceEval t k f c z‖^2) ≤
      jointCost (lastIndex t k) J D W * ((lastIndex t k:ℝ)*divisorLoss C (lastIndex t k)) := by
  have small := (card_le_card sub).trans p.small
  have dp := b.d1
  have lg := log_nonneg (by linarith : 1 ≤ 2*D)
  have sp := sieveConst_pos
  have bp : 0 ≤ jointCost (lastIndex t k) J D W := by unfold jointCost sparseCost; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (common_mass p sub _) bp)
  have mp : 0 ≤ lineMass (commonCoeffs t k f c) (lastIndex t k) := by unfold lineMass; positivity
  rw [jointCost,min_mul_of_nonneg _ _ mp]
  refine le_min ?_ (sparse_box_sieve b small k f c)
  refine (sum_le_sum_of_subset_of_nonneg b.subset (by intros; positivity)).trans
    ((conductor_window_bound small k f c _ b.j1).trans ?_)
  have l := Nat.floor_le (by linarith : 0 ≤ 2*D)
  gcongr

end
end GoldbachReview
