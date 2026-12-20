import BandSwap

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

def bandBoxTotal (s : Finset ℕ) (k : ℕ → ℕ)
    (a : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g)
    (X F B σ : ℝ) (K : ℤ → ℝ → ℂ) (L R : ℝ) :=
  ∑ j ∈ range (maxSource X F),
    ∫ t in Set.Icc L R, bandBoxMass (j+1) s k a hc X F B σ K t

theorem band_box_all {T : ℝ} (xp : 1 < X) (hs : s.card ≤ 10)
    (ht : ∀ q : ℕ, q ≤ maxSource X F → (q.divisors.card:ℝ) ≤ T)
    (ck : ∀ j, Continuous (K j)) (L R : ℝ) :
    bandBoxTotal s k a hc X F B σ K L R ≤
      bandLayerCost X T * arcRestTotal s k a hc X F B σ K (volume.restrict (Set.Icc L R)) := by
  rw [bandBoxTotal,← band_swap,mul_sum]
  exact sum_le_sum fun j hj => band_denom xp hs (ht (j+1) (mem_range.mp hj)) ck L R

lemma band_kernel_cont {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (X W : ℝ) (j : ℤ) :
    Continuous (arcKernel hw X W j) := by
  have a := packet_continuous hw X W {j} (fun _ => 1) ⟨1,1⟩
  have e : sourcePacket hw X W {j} (fun _ => 1) ⟨1,1⟩ = arcKernel hw X W j := by
    funext t
    simp [sourcePacket]
  rwa [e] at a

end
end GoldbachReview
