import BandSweep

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

lemma band_hit (yn : y ≠ 0) {a : ℕ} (ha : a ≤ q)
    (hq : q ≤ maxSource X F) (h : arcOffsetX X (q,a) x/y ∈ Set.Icc L R) :
    ‖arcOtherSum q a X η (arcOffsetX X (q,a) x) F B σ‖^4 ≤ bandSweep X η F B σ y L R x := by
  have hit : ‖arcOtherSum q a X η (arcOffsetX X (q,a) x) F B σ‖^4 =
      bandLocal X η F B σ y L R q (a:ZMod q).val ((a:ℝ)/q) x := by
    have eq : (X/y)*(x-(a:ℝ)/q) = arcOffsetX X (q,a) x/y := by
      simp only [arcOffsetX,div_mul_eq_mul_div]
    rw [bandLocal,eq,bandRead,Set.indicator_of_mem h,mul_div_cancel₀ _ yn]
    simp only [arcOtherSum,arcFold,arcLeftAt,arcRest,ZMod.natCast_zmod_val]
  have l : bandLocal X η F B σ y L R q (a:ZMod q).val ((a:ℝ)/q) x ≤
      bandCover X η F B σ y L R q (a:ZMod q) x := by
    unfold bandCover
    rcases ha.eq_or_lt with e | lt
    · subst a
      have p : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
      rw [div_self p,ZMod.natCast_self,ZMod.val_zero,
        Nat.cast_zero,zero_div,zero_add]
      exact le_add_of_nonneg_left (band_local_nonneg ..)
    · rw [ZMod.val_natCast_of_lt lt]
      exact le_add_of_nonneg_right (band_local_nonneg ..)
  rw [hit]
  refine l.trans ?_
  cases q with
  | zero => exact (NeZero.ne (0:ℕ) rfl).elim
  | succ j =>
    have m : j ∈ range (maxSource X F) := mem_range.mpr hq
    exact (single_le_sum (f:=fun u : ZMod (j+1) => bandCover X η F B σ y L R (j+1) u x)
      (fun _ _ => band_cover_nn ..) (mem_univ _)).trans
      (single_le_sum (f:=fun n => ∑ b : ZMod (n+1), bandCover X η F B σ y L R (n+1) b x)
        (fun _ _ => sum_nonneg fun _ _ => band_cover_nn ..) m)

end
end GoldbachReview
