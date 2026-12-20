import BandActual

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

def bandLayerCost (X T : ℝ) := T^3 * (300*(1+log X))^30

lemma bandLayerCost_nonneg {T : ℝ} (tp : 0 ≤ T) (X : ℝ) : 0 ≤ bandLayerCost X T := by
  unfold bandLayerCost
  positivity

lemma band_conductor_count (M : ℕ) :
    ((range M).filter fun n => n+1 ∣ q).card ≤ q.divisors.card := by
  apply card_le_card_of_injOn (fun n : ℕ => n+1)
  · intro n hn
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hn).2,NeZero.ne _⟩
  · exact fun _ _ _ _ h => Nat.succ.inj h

lemma band_key_count (xp : 1 < X) (hs : s.card ≤ 10) (k : ℕ → ℕ) (h σ : ℝ) :
    ((leftKeys s k X h σ).card:ℝ)^3 ≤ (300*(1+log X))^30 := by
  have a : (leftKeys s k X h σ).card ≤ (lastLevel X + 1)^s.card := by
    rw [← indexSet_card]
    exact card_filter_le _ _
  have b : ((leftKeys s k X h σ).card:ℝ) ≤ ((lastLevel X:ℝ)+1)^s.card := by exact_mod_cast a
  have e := b.trans ((pow_le_pow_right₀ (by simp : (1:ℝ) ≤ (lastLevel X:ℝ)+1) hs).trans
    (pow_le_pow_left₀ (by positivity) (lastLevel_bound xp) 10))
  exact (pow_le_pow_left₀ (by positivity) e 3).trans_eq (by rw [← pow_mul])

lemma band_point {T : ℝ} (xp : 1 < X) (hs : s.card ≤ 10)
    (ht : (q.divisors.card:ℝ) ≤ T) (x : ZMod q) (t : ℝ) :
    ‖arcRest q x.val s k a hc X F B σ K t‖^4 ≤
      bandLayerCost X T * ∑ n ∈ range (maxSource X F) with n+1 ∣ q,
        ∑ u ∈ leftKeys s k X (((n+1:ℕ):ℝ)*F) σ,
          ‖arcResponse q (sampleLayer (n+1) (windowHeight X F B) s k a hc X u)
            (boxCoeff s k a c X) K x t‖^4 := by
  simp only [arcRest,ZMod.natCast_zmod_val]
  refine (fourth_sum _ _).trans ?_
  rw [bandLayerCost,mul_assoc]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity)
    ((Nat.cast_le.mpr (band_conductor_count _)).trans ht) 3) ?_ (by positivity) (by
      have := (Nat.cast_nonneg _).trans ht
      positivity)
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  exact (fourth_sum _ _).trans (mul_le_mul_of_nonneg_right (band_key_count xp hs k _ σ)
    (by positivity))

end
end GoldbachReview
