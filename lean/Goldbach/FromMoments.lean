import Exponents


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical
noncomputable section

variable {q J : ℕ} [NeZero q] {W : Finset (Sample q)}
  {ι : Type*} {s : Finset ι} {v m : ι → ℝ} {d : ι → Sample q → ℂ}
  {K X h θ ν : ℝ}

/-- The analytic fourth moment needed on a layer after removing exceptional terms. -/
def Fourth (W : Finset (Sample q)) (s : Finset ι) (m : ι → ℝ) (d : ι → Sample q → ℂ)
    (K G : ℝ) : Prop :=
  ∀ i ∈ s, (∑ z ∈ W, ‖d i z‖^4) ≤ K^2 * m i^2 * G

/-- The box contains a family of polynomial witnesses and actual individual
    factors. Its moment bounds are inputs, separate from the subproduct tests. -/
structure Box (s : Finset ι) (v m : ι → ℝ) (d : ι → Sample q → ℂ)
    (W : Finset (Sample q)) (J : ℕ) (K X h : ℝ) where
  family : Family s v m W J K
  large : ∀ i ∈ s, ∀ z ∈ W, v i ≤ ‖d i z‖
  scale : 1 < X
  pos : 0 < h
  prod : (∏ i ∈ s, m i) ≤ X*K
  height : (q:ℝ)*J ≤ X^(1/2:ℝ)*K
  band : (q:ℝ)*J ≤ h*K
  fourth : Fourth W s m d K (X^(1/2:ℝ)*K)

theorem Box.single (B : Box s v m d W J K X h) {G : ℝ} (hg : 0 < G)
    (hm : Fourth W s m d K G) :
    ∀ i ∈ s, v i^2 / m i ≤ K * √(G/W.card) := by
  intro i hi
  have y : 0 < (W.card : ℝ) := by exact_mod_cast B.family.hn.card_pos
  have k := B.family.layer.kpos
  have a := B.family.posM i hi
  have b := B.family.posV i hi
  have h4 : (W.card:ℝ)*v i^4 ≤ K^2*m i^2*G := by
    calc
      _ = ∑ _z ∈ W, v i^4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun z hz => pow_le_pow_left₀ b.le (B.large i hi z hz) _
      _ ≤ _ := hm i hi
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by positivity)]
  field_simp
  linarith

theorem Box.scales (B : Box s v m d W J K X h) :
    Scales s (fun i => v i^2 / m i) m ((q:ℝ)*J) W.card (radius W) K X
      (X^2/(∏ i ∈ s, v i)^2) h := by
  have p := B.family.posV
  have mp := prod_pos B.family.posM
  have vp := prod_pos p
  have x : 0 < X := by linarith [B.scale]
  have k := B.family.layer.kpos
  refine ⟨B.family.layer, B.scale, by positivity, B.pos, B.prod, ?_, B.height,
    B.band, B.single (by positivity) B.fourth⟩
  rw [prod_div_distrib, prod_pow, mul_div_cancel₀ _ mp.ne']

theorem Box.base (B : Box s v m d W J K X h)
    (low : h < X^(43/100:ℝ) → Fourth W s m d K (X^(43/100:ℝ)*K))
    (loss : 12*log K ≤ log X/700) :
    saving s (fun i => v i^2/m i) (radius W) h (X^2/(∏ i ∈ s, v i)^2)
      X (3/7) (43/100) (9/3200) := by
  have x : 0 < X := by linarith [B.scale]
  have k := B.family.layer.kpos
  exact basePowers B.scales (fun a => B.single (by positivity) (low a)) loss

theorem Box.improved (B : Box s v m d W J K X h)
    (θlt : θ < ν) (νlt : ν < 1/2)
    (low : h < X^(2/5:ℝ) → Fourth W s m d K (X^(2/5:ℝ)*K))
    (mid : X^(2/5:ℝ) ≤ h → Fourth W s m d K ((q:ℝ)*J))
    (margin : 12*log K ≤ (ν-θ)*log X)
    (gap : 20*log K ≤ (1-2*ν)*log X) (loss : 4*log K ≤ 3*log X/64) :
    θ < (ν+θ)/2 ∧ 0 < min (3/64) (1-2*ν)/2 ∧
      saving s (fun i => v i^2/m i) (radius W) h (X^2/(∏ i ∈ s, v i)^2)
        X θ ν (min (3/64) (1-2*ν)/2) := by
  have x : 0 < X := by linarith [B.scale]
  have k := B.family.layer.kpos
  exact improvedPowers B.scales θlt νlt (fun a => B.single (by positivity) (low a))
    (fun a => B.single B.family.layer.posH (mid a)) margin gap loss

end
end GoldbachReview
