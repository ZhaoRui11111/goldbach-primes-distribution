import BandLocal

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section


open Real Filter
variable {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g} {u : Indices s}
  {X F B σ L R H η : ℝ} {q f J : ℕ} [NeZero q] [NeZero f]
  {K : ℤ → ℝ → ℂ}

variable {y G t x : ℝ} {i : ℕ}

def bandCover (X η F B σ y L R : ℝ) (q : ℕ) [NeZero q] (a : ZMod q) (x : ℝ) :=
  bandLocal X η F B σ y L R q a.val ((a.val:ℝ)/q) x +
  bandLocal X η F B σ y L R q a.val ((a.val:ℝ)/q+1) x

def bandSweep (X η F B σ y L R x : ℝ) :=
  ∑ j ∈ range (maxSource X F), ∑ a : ZMod (j+1),
    bandCover X η F B σ y L R (j+1) a x

lemma band_cover_nn (X η F B σ y L R : ℝ) (q : ℕ) [NeZero q] (a : ZMod q) (x : ℝ) :
    0 ≤ bandCover X η F B σ y L R q a x :=
  add_nonneg (band_local_nonneg ..) (band_local_nonneg ..)

lemma band_sweep_nn (X η F B σ y L R x : ℝ) :
    0 ≤ bandSweep X η F B σ y L R x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => band_cover_nn ..

lemma band_sweep_area (xp : 0 < X) (yn : y ≠ 0) (η F B σ L R : ℝ) :
    Integrable (bandSweep X η F B σ y L R) ∧
    X * (∫ x, bandSweep X η F B σ y L R x) =
      2*(|y| * bandCombined X η F B σ (fun t => y*t) L R) := by
  let g := bandCover X η F B σ y L R
  have c (q : ℕ) [NeZero q] (a : ZMod q) (_ : a ∈ univ) :
      Integrable (g q a) :=
    (band_local_int xp yn η F B σ L R q a.val _).add (band_local_int xp yn η F B σ L R q a.val _)
  have d (j : ℕ) (_ : j ∈ range (maxSource X F)) :
      Integrable (fun t => ∑ a : ZMod (j+1), g (j+1) a t) :=
    integrable_finsetSum _ (c (j+1))
  refine ⟨integrable_finsetSum _ d,?_⟩
  unfold bandSweep bandCombined
  rw [integral_finsetSum _ d,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have ih (a : ZMod (j+1)) (_ : a ∈ univ) :
      IntegrableOn (fun t => ‖arcOtherSum (j+1) a.val X η (y*t) F B σ‖^4) (Set.Icc L R) :=
    ((band_other_cont (v:=fun t => y*t) (by fun_prop) a.val).norm.pow 4).integrableOn_Icc
  unfold bandOther
  rw [integral_finsetSum _ (c (j+1)),integral_finsetSum _ ih,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold g bandCover
  rw [integral_add (band_local_int xp yn _ _ _ _ _ _ _ _ _)
    (band_local_int xp yn _ _ _ _ _ _ _ _ _),mul_add,band_local_area xp,band_local_area xp,two_mul]

end
end GoldbachReview
