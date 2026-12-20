import BandMajorant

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

lemma band_stage_area {D U : ℝ} (xp : 1 < X) (dp : 0 ≤ D) (up : 0 ≤ U)
    (un : bandCombined X η 1 B σ (fun t => t) (-2) 2 ≤ U)
    (big : ∀ {F : ℝ}, 1 ≤ F → F ≤ X^(1/2:ℝ) → ∀ y : ℝ, F ≤ |y| →
      F * bandCombined X η F B σ (fun t => y*t) 1 2 ≤ D)
    (i : ℕ) : Integrable (bandStage X η B σ i) ∧
    X * (∫ x, bandStage X η B σ i x) ≤ 2*(U+2*D) := by
  have xp' := zero_lt_one.trans xp
  by_cases b : i=0
  · have e : bandStage X η B σ i = bandSweep X η 1 B σ 1 (-2) 2 := by
      funext x
      simp [bandStage,b]
    rw [e]
    obtain ⟨a,r⟩ := band_sweep_area xp' one_ne_zero η 1 B σ (-2) 2
    simp only [abs_one,one_mul] at r
    exact ⟨a,by linarith⟩
  let F := (2:ℝ)^i
  have fp : 1 ≤ F := one_le_pow₀ (by norm_num)
  have p := zero_lt_one.trans_le fp
  have e : bandStage X η B σ i = fun x => bandSweep X η F B σ F 1 2 x +
      bandSweep X η F B σ (-F) 1 2 x := by
    funext x
    simp only [bandStage,ite_eq_right b,F]
  rw [e]
  obtain ⟨a,r⟩ := band_sweep_area xp' p.ne' η F B σ 1 2
  obtain ⟨c,t⟩ := band_sweep_area xp' (neg_ne_zero.mpr p.ne') η F B σ 1 2
  refine ⟨a.add c,?_⟩
  rw [integral_add a c,mul_add,r,t,abs_neg,abs_of_pos p]
  rcases le_or_gt F (X^(1/2:ℝ)) with hi|hi
  · have u := big fp hi F (by rw [abs_of_pos p])
    have v := big fp hi (-F) (by rw [abs_neg,abs_of_pos p])
    linarith only [u,v,up]
  · have z : maxSource X F = 0 := Nat.floor_eq_zero.mpr
      ((div_lt_iff₀ p).mpr (by linarith))
    simp only [bandCombined,z,range_zero,sum_empty,mul_zero,add_zero]
    positivity

lemma band_circle_area {D U : ℝ} (xp : 1 < X) (G : ℝ) (dp : 0 ≤ D) (up : 0 ≤ U)
    (un : bandCombined X (primeWidth X G) 1 B σ (fun t => t) (-2) 2 ≤ U)
    (big : ∀ {F : ℝ}, 1 ≤ F → F ≤ X^(1/2:ℝ) → ∀ y : ℝ, F ≤ |y| →
      F * bandCombined X (primeWidth X G) F B σ (fun t => y*t) 1 2 ≤ D) :
    IntegrableOn (fun x => circleOther X G B σ x ^ 4) (Set.Ioc 0 1) ∧
    X * (∫ x in Set.Ioc (0:ℝ) 1, circleOther X G B σ x ^ 4) ≤
      ((depth X:ℝ)+1)*(2*(U+2*D)) := by
  let S := range (depth X+1)
  let f := bandStage X (primeWidth X G) B σ
  have p (i : ℕ) := band_stage_area xp dp up un big i
  have m (i : ℕ) (_ : i ∈ S) : Integrable (f i) := (p i).1
  have g := integrable_finsetSum S m
  have e := setIntegral_le_integral (s:=Set.Ioc (0:ℝ) 1) g
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => band_stage_nn ..)
  have a : ∀ᵐ x ∂volume.restrict (Set.Ioc (0:ℝ) 1),
      circleOther X G B σ x ^ 4 ≤ ∑ i ∈ S, f i x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact band_major xp G B σ hx
  have i : IntegrableOn (fun x => circleOther X G B σ x ^ 4) (Set.Ioc 0 1) := g.integrableOn.mono'
    (((other_measurable X (primeWidth X G) B σ).pow_const 4).aestronglyMeasurable)
    (by
      filter_upwards [a] with x hx
      rw [Real.norm_of_nonneg (show 0 ≤ circleOther X G B σ x ^ 4 by positivity)]
      exact hx)
  refine ⟨i,(mul_le_mul_of_nonneg_left ((integral_mono_ae i g.integrableOn a).trans e)
    (zero_lt_one.trans xp).le).trans ?_⟩
  rw [integral_finsetSum _ m,mul_sum]
  exact (sum_le_sum (s:=S) fun j _ => (p j).2).trans_eq
    (by rw [sum_const,nsmul_eq_mul]; simp [S])

end
end GoldbachReview
