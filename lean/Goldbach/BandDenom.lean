import BandCount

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

def bandBoxMass (q : ℕ) [NeZero q] (s : Finset ℕ) (k : ℕ → ℕ)
    (a : ℕ → ArithmeticFunction ℝ) (hc : ContDiff ℝ ∞ c.g)
    (X F B σ : ℝ) (K : ℤ → ℝ → ℂ) (t : ℝ) :=
  ∑ x : ZMod q, ‖arcRest q x.val s k a hc X F B σ K t‖^4

lemma band_response_cont (ck : ∀ j, Continuous (K j)) :
    Continuous (arcResponseB s k a hc f q J X u K) := by
  refine continuous_finsetSum _ fun _ _ => Continuous.pow (Continuous.norm ?_) _
  exact continuous_finsetSum _ fun z _ => continuous_const.mul (ck z.2)

lemma band_box_cont (ck : ∀ j, Continuous (K j)) :
    Continuous (bandBoxMass q s k a hc X F B σ K) := by
  refine continuous_finsetSum _ fun _ _ => Continuous.pow (Continuous.norm ?_) _
  refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => ?_
  exact continuous_finsetSum _ fun z _ => continuous_const.mul (ck z.2)

lemma band_denom {T : ℝ} (xp : 1 < X) (hs : s.card ≤ 10)
    (ht : (q.divisors.card:ℝ) ≤ T) (ck : ∀ j, Continuous (K j)) (L R : ℝ) :
    (∫ t in Set.Icc L R, bandBoxMass q s k a hc X F B σ K t) ≤
      bandLayerCost X T * ∑ n ∈ range (maxSource X F) with n+1 ∣ q,
        ∑ u ∈ leftKeys s k X (((n+1:ℕ):ℝ)*F) σ,
          arcLayerIntegral s k a hc (n+1) q (windowHeight X F B) X u K
            (volume.restrict (Set.Icc L R)) := by
  let N := (range (maxSource X F)).filter fun n => n+1 ∣ q
  let U := fun n : ℕ => leftKeys s k X (((n+1:ℕ):ℝ)*F) σ
  let g := fun (n : ℕ) u => arcResponseB s k a hc (n+1) q (windowHeight X F B) X u K
  let μ := volume.restrict (Set.Icc L R)
  have m (n : ℕ) (u : Indices s) (_hu : u ∈ U n) : Integrable (g n u) μ :=
    (band_response_cont ck).integrableOn_Icc
  have d (n : ℕ) (_hn : n ∈ N) : Integrable (fun t => ∑ u ∈ U n, g n u t) μ :=
    integrable_finsetSum _ (m n)
  have p (t : ℝ) : bandBoxMass q s k a hc X F B σ K t ≤
      bandLayerCost X T * ∑ n ∈ N, ∑ u ∈ U n, g n u t := by
    refine (sum_le_sum fun x _ => band_point (k:=k) (a:=a) (hc:=hc) (F:=F) (B:=B)
      (σ:=σ) (K:=K) xp hs ht x t).trans_eq ?_
    rw [← mul_sum,sum_comm]
    congr 1
    exact sum_congr rfl fun _ _ => sum_comm
  refine (integral_mono (μ:=μ) (band_box_cont ck).integrableOn_Icc
    ((integrable_finsetSum N d).const_mul _) p).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ d]
  congr 1
  exact sum_congr rfl fun n _ => integral_finsetSum _ (m n)

end
end GoldbachReview
