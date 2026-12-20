import LayerBounds

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview

open Real

variable {ι : Type*}

/-- Positive inputs and the two analytic subproduct estimates from (12).
    The scalar K absorbs all fixed constants. No conclusion is a field. -/
structure Layer (s : Finset ι) (P M : ι → ℝ) (H Y R K : ℝ) : Prop where
  posP : ∀ i ∈ s, 0 < P i
  posM : ∀ i ∈ s, 0 < M i
  posH : 0 < H
  posY : 0 < Y
  K3 : 3 ≤ K
  R1 : 1 ≤ R
  RY : R ≤ Y
  size : Y ≤ 3*H
  ordinary : ∀ a ⊆ s, (∏ i ∈ a, P i) ≤ K * max (H/Y) ((∏ i ∈ a, M i)/Y)
  joint : ∀ a ⊆ s, (∏ i ∈ a, P i) ≤ K * max (√(H*Y)/R) ((∏ i ∈ a, M i)/R)

variable {s : Finset ι} {P M : ι → ℝ} {H Y R K : ℝ}

lemma logMax {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (max a b) = max (log a) (log b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hb h)]

lemma Layer.kpos (T : Layer s P M H Y R K) : 0 < K := by linarith [T.K3]
lemma Layer.rpos (T : Layer s P M H Y R K) : 0 < R := by linarith [T.R1]

theorem Layer.toTests (T : Layer s P M H Y R K) :
    Tests s (fun i => log (P i)) (fun i => log (M i)) (log H) (log Y) (log R) (log K) := by
  have h := T.posH
  have y := T.posY
  have k := T.kpos
  have r := T.rpos
  refine ⟨log_nonneg (by linarith [T.K3]), ?_, log_nonneg T.R1, log_le_log r T.RY, ?_, ?_⟩
  · rw [← log_mul h.ne' k.ne']
    exact log_le_log y (T.size.trans (by nlinarith [T.K3]))
  · intro a ha
    have pa := prod_pos (s := a) (f := P) fun i hi => T.posP i (ha hi)
    have ma := prod_pos (s := a) (f := M) fun i hi => T.posM i (ha hi)
    have z := log_le_log pa (T.ordinary a ha)
    rw [log_mul k.ne' (by positivity), logMax (by positivity) (by positivity),
        log_div h.ne' y.ne', log_div ma.ne' y.ne',
        log_prod (fun i hi => (T.posP i (ha hi)).ne'),
        log_prod (fun i hi => (T.posM i (ha hi)).ne')] at z
    exact z
  · intro a ha
    have pa := prod_pos (s := a) (f := P) fun i hi => T.posP i (ha hi)
    have ma := prod_pos (s := a) (f := M) fun i hi => T.posM i (ha hi)
    have z := log_le_log pa (T.joint a ha)
    rw [log_mul k.ne' (by positivity), logMax (by positivity) (by positivity),
        log_div (by positivity) r.ne', log_div ma.ne' r.ne',
        log_sqrt (by positivity), log_mul h.ne' y.ne',
        log_prod (fun i hi => (T.posP i (ha hi)).ne'),
        log_prod (fun i hi => (T.posM i (ha hi)).ne')] at z
    exact z

lemma Layer.singleLogs (T : Layer s P M H Y R K) {H₁ : ℝ} (h₁ : 0 < H₁)
    (single : ∀ i ∈ s, P i ≤ K * √(H₁/Y)) :
    ∀ i ∈ s, log (P i) ≤ log K + (log H₁-log Y)/2 := by
  intro i hi
  have y := T.posY
  have z := log_le_log (T.posP i hi) (single i hi)
  rwa [log_mul T.kpos.ne' (by positivity), log_sqrt (by positivity),
        log_div h₁.ne' y.ne'] at z

variable [DecidableEq ι]

/-- The joint bound (15) before asymptotic simplification. Y*R = sqrt(Y*E). -/
theorem jointBound (T : Layer s P M H Y R K) {H₁ : ℝ} (hh : H ≤ H₁)
    (single : ∀ i ∈ s, P i ≤ K * √(H₁/Y)) :
    (∏ i ∈ s, P i) * Y * R ≤ max (K^3 * √(H^3*H₁)) (K^2 * ∏ i ∈ s, M i) := by
  have h := T.posH
  have y := T.posY
  have k := T.kpos
  have r := T.rpos
  have h₁ := h.trans_le hh
  have pp := prod_pos T.posP
  have mm := prod_pos T.posM
  have z := jointLog T.toTests (log_le_log h hh) (T.singleLogs h₁ single)
  rw [← log_le_log_iff (by positivity) (by positivity), logMax (by positivity) (by positivity),
    log_mul (by positivity) r.ne', log_mul pp.ne' y.ne',
    log_mul (by positivity) (by positivity), log_sqrt (by positivity),
    log_mul (by positivity) h₁.ne', log_mul (by positivity) mm.ne',
    log_pow, log_pow, log_pow, log_prod (fun i hi => (T.posP i hi).ne'),
    log_prod (fun i hi => (T.posM i hi).ne')]
  push_cast
  exact z

/-- The finite product inequality (20) with the sharper coefficient K^4.
    D = H²/W, W = product of M. No restriction on the number of factors. -/
theorem finiteProduct (T : Layer s P M H Y R K)
    (single : ∀ i ∈ s, P i ≤ K * √(H/Y)) :
    let W := ∏ i ∈ s, M i
    let D := H^2/W
    (∏ i ∈ s, P i) * R^2 / W ≤ K^4 * max D (max (D ^ (2/3 : ℝ)) (R ^ (-1/2 : ℝ))) := by
  have h := T.posH
  have k := T.kpos
  have r := T.rpos
  have pp := prod_pos T.posP
  have mm := prod_pos T.posM
  have z := productLog T.toTests (T.singleLogs h single)
  dsimp only
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_div (by positivity) mm.ne', log_mul pp.ne' (by positivity),
    log_mul (by positivity) (by positivity), logMax (by positivity) (by positivity),
    logMax (by positivity) (by positivity), log_rpow (by positivity), log_rpow r,
    log_div (by positivity) mm.ne', log_pow, log_pow, log_pow,
    log_prod (fun i hi => (T.posP i hi).ne'), log_prod (fun i hi => (T.posM i hi).ne')]
  push_cast
  convert z using 1
  ring_nf

end GoldbachReview
