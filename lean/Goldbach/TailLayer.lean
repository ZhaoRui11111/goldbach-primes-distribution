import TailScale

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset

namespace GoldbachReview

open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open Filter
open MeasureTheory



variable {X G B σ F A W η x y t h L M : ℝ} {U : ℝ → ℝ} {k : ℤ}


variable {s : Finset ℕ} {a : ℕ → ArithmeticFunction ℝ} {d : ℕ → ℕ}
  {f q J : ℕ} [NeZero q] [NeZero f] {u : Indices s} {z : Sample f}

lemma tail_layer_significant (m : z ∈ sampleLayer f J s d a standardCutoff_smooth X u) :
    z ∈ significant f J s d a standardCutoff X :=
  (mem_filter.mp (mem_filter.mp m).1).1

lemma TailScale.layer_size (h : TailScale X B) (fp : 1 ≤ F) (ef : f ≤ maxSource X F)
    (s : Finset ℕ) (d : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ) (u : Indices s) :
    ((sampleLayer f (windowHeight X F B) s d a standardCutoff_smooth X u).card:ℝ) ≤
    3*X := by
  have hw := h.height f F fp (from_window h.scale fp ef)
  have ht : Heights (sampleLayer f (windowHeight X F B) s d a standardCutoff_smooth X u)
      (windowHeight X F B) :=
    fun _ m => (significant_iff.mp (tail_layer_significant m)).1
  have t := hw.height
  rw [← sqrt_eq_rpow,mul_self_sqrt h.pos.le] at t
  exact (ht.size hw.j1).trans (mul_le_mul_of_nonneg_left t (by norm_num))

lemma TailScale.coeff (h : TailScale X B) (fp : 1 ≤ F) (ef : f ≤ maxSource X F)
    (hs : s.card ≤ 10) (act : Active s d X η)
    (kind : ∀ i ∈ s, InputKind (muCut X) (a i))
    (m : z ∈ sampleLayer f J s d a standardCutoff_smooth X u) :
    ‖boxCoeff s d a standardCutoff X z‖ ≤ X := by
  have b := h.allowance
  have p := fixed_source_mass hs act b.logsOnly (by linarith [b.budget,b.big])
    h.large fp kind standardCutoff z.2
  have c : (toSource z).1 ∈ fixedSources (maxSource X F) :=
    fixedSources_mem.mpr ⟨⟨NeZero.one_le (n:=f),ef⟩,(significant_iff.mp (tail_layer_significant m)).2.1⟩
  have t : ‖boxCoeff s d a standardCutoff X z‖^2 ≤ X :=
    (single_le_sum (f:=fun i => ‖sourceCoeff s d a standardCutoff X (i,z.2)‖^2)
      (fun _ _ => sq_nonneg _) c).trans (p.trans h.source)
  nlinarith only [t,h.scale,sq_nonneg (‖boxCoeff s d a standardCutoff X z‖-1)]

lemma TailScale.factor (h : TailScale X B) (fp : 1 ≤ F) (ef : f ≤ maxSource X F)
    (dv : f ∣ q) (b : ℕ)
    (m : z ∈ sampleLayer f J s d a standardCutoff_smooth X u) :
    ‖arcFactor q b (toSource z).1‖ ≤ X := by
  have c : (toSource z).1 ∈ arcSources q :=
    arcSources_mem.mpr ⟨dv,(significant_iff.mp (tail_layer_significant m)).2.1⟩
  refine (arcFactor_bound c b).trans ((div_le_self (sqrt_nonneg _)
    (show (1:ℝ) ≤ q.totient by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))).trans ?_)
  have r : (f:ℝ) ≤ X := (Nat.cast_le.mpr ef).trans (tail_source_limit h.scale fp)
  exact (sqrt_le_sqrt r).trans (by rw [sqrt_eq_rpow]; exact rpow_le_self_of_one_le h.scale.le (by norm_num))

end
end GoldbachReview
