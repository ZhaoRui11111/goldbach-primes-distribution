import BandDenom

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

lemma band_multiples (M f : ℕ) (hf : 0 < f) (g b : ℕ → ℝ)
    (eq : ∀ k, g (f*(k+1)-1) = b k) :
    (∑ j ∈ range M with f ∣ j+1, g j) = ∑ k ∈ range (M/f), b k := by
  symm
  refine sum_bij (fun k _ => f*(k+1)-1) ?_ ?_ ?_ (fun k _ => (eq k).symm)
  · intro k hk
    have p := (Nat.le_div_iff_mul_le hf).mp
      (show k+1 ≤ M/f from mem_range.mp hk)
    rw [mul_comm] at p
    have v := Nat.mul_pos hf (Nat.succ_pos k)
    rw [mem_filter,mem_range,Nat.sub_add_cancel v]
    exact ⟨lt_of_lt_of_le (Nat.sub_lt v (by decide : (0:ℕ)<1)) p,Nat.dvd_mul_right _ _⟩
  · intro i _ j _ e
    have a := Nat.mul_pos hf (Nat.succ_pos i)
    have c := Nat.mul_pos hf (Nat.succ_pos j)
    have h := congrArg (fun n : ℕ => n+1) e
    rw [Nat.sub_add_cancel a,Nat.sub_add_cancel c] at h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hf h)
  · intro j hj
    obtain ⟨h,⟨k,e⟩⟩ := mem_filter.mp hj
    rw [mem_range] at h
    have kp : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at e)
    refine ⟨k-1,mem_range.mpr ?_,by rw [Nat.sub_add_cancel kp,← e]; simp⟩
    change k-1+1 ≤ M/f
    rw [Nat.sub_add_cancel kp,Nat.le_div_iff_mul_le hf,mul_comm,← e]
    exact h

lemma band_multiples_nezero (M f : ℕ) [NeZero f] (g : ∀ q : ℕ, [NeZero q] → ℝ) :
    (∑ j ∈ range M with f ∣ j+1, g (j+1)) = ∑ k ∈ range (M/f), g (f*(k+1)) := by
  refine band_multiples M f (NeZero.pos f) _ _ fun k => ?_
  have t (x y : ℕ) [NeZero x] [NeZero y] (e : x=y) : g x = g y := by
    subst y
    rfl
  exact t _ _ (Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos f) (Nat.succ_pos k)))

theorem band_swap (s : Finset ℕ) (k : ℕ → ℕ)
    (a : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g)
    (X F B σ : ℝ) (K : ℤ → ℝ → ℂ) (μ : Measure ℝ) :
    (∑ j ∈ range (maxSource X F),
      ∑ n ∈ range (maxSource X F) with n+1 ∣ j+1,
        ∑ u ∈ leftKeys s k X (((n+1:ℕ):ℝ)*F) σ,
          arcLayerIntegral s k a hc (n+1) (j+1) (windowHeight X F B) X u K μ) =
    arcRestTotal s k a hc X F B σ K μ := by
  simp_rw [sum_filter]
  rw [sum_comm,arcRestTotal]
  refine sum_congr rfl fun n _ => ?_
  let H : ∀ q : ℕ, [NeZero q] → ℝ := fun q _ =>
    ∑ u ∈ leftKeys s k X (((n+1:ℕ):ℝ)*F) σ,
      arcLayerIntegral s k a hc (n+1) q (windowHeight X F B) X u K μ
  rw [← sum_filter]
  refine (band_multiples_nezero (maxSource X F) (n+1) H).trans ?_
  unfold H
  rw [sum_comm]
  rw [show leftKeys s k X (((n+1:ℕ):ℝ)*F) σ =
    (indexSet s (lastLevel X)).filter (fun u => u ∈ leftKeys s k X (((n+1:ℕ):ℝ)*F) σ)
    from by ext; simp [leftKeys],sum_filter]
  rfl

end
end GoldbachReview
