import GaussSmallCost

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

variable {q a n : ℕ} [NeZero q] {s t : Source}

variable {G B : ℝ}

def tinyMajor (X η B x : ℝ) := ∑ i ∈ range (depth X+1), ‖arcFold X η (tinyMap X η B i x)‖^2

theorem gauss_tiny (gp : 0 ≤ G) (bp : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∃ H : ℝ → ℝ, IntegrableOn H (Set.Ioc 0 1) ∧
      (∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ (q a i : ℕ) [NeZero q], (q,a) ∈ arcList X →
        x ∈ scaleTile X (q,a) i →
        ‖arcTiny q a X (primeWidth X G) (arcOffsetX X (q,a) x) (2^i) B‖^2 ≤ H x) ∧
      X*(∫ x in Set.Ioc (0:ℝ) 1, H x) ≤ log X^(-G-10) := by
  filter_upwards [tinyCost_eventually gp bp,eventually_gt_atTop 1,primeWidth_bounds gp,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X d xp w l
  let η := primeWidth X G
  let f := fun (i : ℕ) (x : ℝ) => ‖arcFold X η (tinyMap X η B i x)‖^2
  obtain ⟨ih,hi⟩ := gauss_integral_sum (X:=X) (range (depth X+1)) f
    (foldCost X^2*tinyCost X η B) (fun i _ => tinyMap_integral xp l w.1 w.2.1 bp i)
  refine ⟨tinyMajor X η B,ih,?_,hi.trans d⟩
  intro x hx q a i inst ha t
  rw [← tinyMap_tile xp (primeWidth X G) B ⟨hx.1.le,hx.2⟩ ha t]
  exact single_le_sum (f:=fun j => f j x) (fun _ _ => sq_nonneg _) (tile_index xp.le ha t)

end
end GoldbachReview
