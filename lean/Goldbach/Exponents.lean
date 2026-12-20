import LayerBridge


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
noncomputable section

variable {ι : Type*} {s : Finset ι} {P M : ι → ℝ}
  {H Y R K X U h θ ν σ : ℝ}

/-- Either (17) with the loss absorbed halfway down to θ, or (18) for
    every factor. This only asserts the alternative on one layer. -/
def saving (s : Finset ι) (P : ι → ℝ) (R h U X θ ν σ : ℝ) : Prop :=
  R^2/(h*U) ≤ X^(-(ν+θ)/2) ∨
    ∀ i ∈ s, P i * min (h^2) (h*U) * U^(1/32:ℝ) ≤ X^(1-σ)

lemma logMin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (min a b) = min (log a) (log b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, min_eq_left (log_le_log ha h)]
  · rw [min_eq_right h, min_eq_right (log_le_log hb h)]

theorem realise (hp : ∀ i ∈ s, 0 < P i) (hr : 0 < R) (hh : 0 < h) (hu : 0 < U)
    (hx : 0 < X) {b : ℝ}
    (margin : 12*log K ≤ (ν-θ)*log X) (hb : σ*log X ≤ b)
    (split : controlled s (fun i => log (P i)) (log R) (log h) (log U)
      (ν*log X) (log K) (log X) b) :
    saving s P R h U X θ ν σ := by
  rcases split with a|a
  · left
    rw [← log_le_log_iff (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_mul hh.ne' hu.ne', log_pow, log_rpow hx]
    push_cast
    linarith
  · right
    intro i hi
    have p := hp i hi
    have d := a i hi
    unfold fee at d
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul p.ne' (by positivity), logMin (by positivity) (by positivity),
      log_mul hh.ne' hu.ne', log_pow, log_rpow hu, log_rpow hx]
    push_cast
    linarith

structure Scales (s : Finset ι) (P M : ι → ℝ) (H Y R K X U h : ℝ) : Prop where
  layer : Layer s P M H Y R K
  x : 1 < X
  u : 0 < U
  f : 0 < h
  prod : (∏ i ∈ s, M i) ≤ X*K
  identity : U = X^2/((∏ i ∈ s, M i)*(∏ i ∈ s, P i))
  height : H ≤ X^(1/2:ℝ)*K
  band : H ≤ h*K
  single : ∀ i ∈ s, P i ≤ K * √((X^(1/2:ℝ)*K)/Y)

theorem Scales.logs (A : Scales s P M H Y R K X U h) :
    (∑ i ∈ s, log (M i)) ≤ log X+log K ∧
    log U = 2*log X - (∑ i ∈ s, log (M i)) - ∑ i ∈ s, log (P i) ∧
    log H ≤ log X/2+log K ∧ log H ≤ log h+log K ∧
    ∀ i ∈ s, log (P i) ≤ log K+(log X/2+log K-log Y)/2 := by
  have x : 0 < X := by linarith [A.x]
  have T := A.layer
  have k := T.kpos
  have m := prod_pos T.posM
  have p := prod_pos T.posP
  have w := log_le_log m A.prod
  have d := log_le_log T.posH A.height
  have b := log_le_log T.posH A.band
  have a := T.singleLogs (by positivity) A.single
  rw [log_prod (fun i hi => (T.posM i hi).ne'), log_mul x.ne' k.ne'] at w
  rw [log_mul (by positivity) k.ne', log_rpow x] at d a
  rw [log_mul A.f.ne' k.ne'] at b
  refine ⟨w, ?_, by linarith, b, fun i hi => by linarith [a i hi]⟩
  rw [A.identity, log_div (by positivity) (by positivity), log_pow, log_mul m.ne' p.ne',
      log_prod (fun i hi => (T.posM i hi).ne'), log_prod (fun i hi => (T.posP i hi).ne')]
  push_cast
  ring

theorem Scales.low (A : Scales s P M H Y R K X U h) {c : ℝ}
    (low : h < X^c → ∀ i ∈ s, P i ≤ K * √((X^c*K)/Y)) :
    log h < c*log X → ∀ i ∈ s, log (P i) ≤ log K+(c*log X+log K-log Y)/2 := by
  have x : 0 < X := by linarith [A.x]
  have k := A.layer.kpos
  intro a
  have lt : h < X^c := by rwa [← log_lt_log_iff A.f (by positivity), log_rpow x]
  have h' := A.layer.singleLogs (by positivity) (low lt)
  rwa [log_mul (by positivity) k.ne', log_rpow x] at h'

variable [DecidableEq ι]

/-- Base manuscript. The choice 9/3200 leaves half of 9/1600 in reserve. -/
theorem basePowers (A : Scales s P M H Y R K X U h)
    (low : h < X^(43/100:ℝ) → ∀ i ∈ s, P i ≤ K * √((X^(43/100:ℝ)*K)/Y))
    (loss : 12*log K ≤ log X/700) :
    saving s P R h U X (3/7) (43/100) (9/3200) := by
  obtain ⟨w,u,d,b,a⟩ := A.logs
  have p := baseSplit A.layer.toTests w u d b a (by
    intro l i hi; linarith only [A.low low (by linarith only [l]) i hi])
  have x := log_pos A.x
  apply realise (K := K) A.layer.posP A.layer.rpos A.f A.u (by linarith [A.x])
    (b := 9*log X/1600-2*log K) (by linarith) (by linarith)
  convert p using 1
  ring

/-- Strengthened manuscript, for each fixed θ below 1/2. -/
theorem improvedPowers (A : Scales s P M H Y R K X U h)
    (θlt : θ < ν) (νlt : ν < 1/2)
    (low : h < X^(2/5:ℝ) → ∀ i ∈ s, P i ≤ K * √((X^(2/5:ℝ)*K)/Y))
    (mid : X^(2/5:ℝ) ≤ h → ∀ i ∈ s, P i ≤ K * √(H/Y))
    (margin : 12*log K ≤ (ν-θ)*log X)
    (gap : 20*log K ≤ (1-2*ν)*log X) (loss : 4*log K ≤ 3*log X/64) :
    θ < (ν+θ)/2 ∧ 0 < min (3/64) (1-2*ν)/2 ∧
      saving s P R h U X θ ν (min (3/64) (1-2*ν)/2) := by
  obtain ⟨w,u,d,b,a⟩ := A.logs
  have xp : 0 < X := by linarith [A.x]
  have x := log_pos A.x
  refine ⟨by linarith, half_pos (lt_min (by norm_num) (by linarith)), ?_⟩
  refine realise A.layer.posP A.layer.rpos A.f A.u xp
    (b := min (3*log X/64) (log X-2*(ν*log X))/2) margin ?_ ?_
  · rcases le_total (3/64:ℝ) (1-2*ν) with r|r
    · rw [min_eq_left r, min_eq_left (by nlinarith : 3*log X/64 ≤ log X-2*(ν*log X))]
      linarith
    · rw [min_eq_right r, min_eq_right (by nlinarith : log X-2*(ν*log X) ≤ 3*log X/64)]
      linarith
  refine improvedSplit A.layer.toTests w u d b a ?_ ?_ (by linarith) loss
  · intro l i hi; linarith only [A.low low (by linarith only [l]) i hi]
  · intro t
    have ht : X^(2/5:ℝ) ≤ h := by
      rw [← log_le_log_iff (by positivity) A.f, log_rpow xp]; linarith
    exact A.layer.singleLogs A.layer.posH (mid ht)

end
end GoldbachReview
