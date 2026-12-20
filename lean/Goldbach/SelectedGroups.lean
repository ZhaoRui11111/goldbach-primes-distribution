import FractionGroup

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
end GoldbachReview
