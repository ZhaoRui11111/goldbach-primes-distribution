import MajorLifts

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.PrimeDistribution

variable {q a N s : ℕ} {x y X θ b A B P : ℝ}

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {β T : ℝ}

variable {m : ℕ} [NeZero q] [NeZero m]


lemma major_model_norm (xp : 0 ≤ X) (β : ℝ) (a m : ℕ) :
    ‖majorModel (2*X) β m a‖ ≤ 2*X/(m.totient:ℝ) := by
  have h : ‖∫ t in (0:ℝ)..2*X, e (β*t)‖ ≤ 1*|2*X-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => (norm_e _).le)
  rw [one_mul,sub_zero,abs_of_nonneg (by positivity : 0 ≤ 2*X)] at h
  unfold majorModel majorDensity
  split
  · rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  · rw [zero_mul,norm_zero]
    positivity

lemma major_model_total (d : q ∣ m) (ha : a.Coprime q) (xp : 0 ≤ X) (β : ℝ) :
    (∑ r ∈ majorLifts d a, ‖majorModel (2*X) β m r.val‖) ≤ 2*X/(q.totient:ℝ) := by
  rw [← sum_filter_of_ne (p:=fun r : ZMod m => r.val.Coprime m) ?_,major_unit_image d ha,
    sum_image (fun _ _ _ _ h => Units.ext h)]
  · exact continuous_mass d (ZMod.unitOfCoprime a ha)
      (fun u => majorModel (2*X) β m (u:ZMod m).val)
      (fun _ _ => major_model_norm xp β _ _)
  · intro r _ h
    by_contra n
    simp [majorModel,majorDensity,n] at h

lemma major_partner_total (d : q ∣ m) (x1 : 1 ≤ X) (qx : (q:ℝ) ≤ 2*X)
    (a N : ℕ) (β : ℝ) :
    (∑ r ∈ majorLifts d a, ‖majorColumn (2*X) β m ((N:ZMod m)-r).val‖) ≤
      2*(2*X)/q * log (2*X) := by
  refine (sum_le_sum fun _ _ => major_column_norm _ _ _ _).trans ?_
  rw [major_partner_mass]
  exact major_psi_bound (by linarith) le_rfl (NeZero.one_le) qx _

def majorPair (d : q ∣ m) (a N : ℕ) (X β γ : ℝ) :=
  ∑ r ∈ majorLifts d a, (majorColumn (2*X) β m r.val *
    majorColumn (2*X) γ m ((N:ZMod m)-r).val -
      majorModel (2*X) β m r.val * majorModel (2*X) γ m ((N:ZMod m)-r).val)

theorem major_pair_error (d : q ∣ m) (ha : a.Coprime q)
    (x1 : 1 ≤ X) (qx : (q:ℝ) ≤ 2*X) (N : ℕ) {γ : ℝ}
    (phase : |β| ≤ 2*T/X) (phase' : |γ| ≤ 2*T/X) :
    ‖majorPair d a N X β γ‖ ≤
      majorCost X T m * (2*(2*X)/q * log (2*X) + 2*X/(q.totient:ℝ)) := by
  have mp : 1 ≤ m := NeZero.one_le
  have cp : 0 ≤ majorCost X T m :=
    (norm_nonneg _).trans (major_column_bound x1 mp 0 phase)
  exact replace_columns (majorLifts d a)
    (fun r => majorColumn (2*X) β m r.val)
    (fun r => majorColumn (2*X) γ m ((N:ZMod m)-r).val)
    (fun r => majorModel (2*X) β m r.val)
    (fun r => majorModel (2*X) γ m ((N:ZMod m)-r).val)
    cp (fun _ _ => major_column_bound x1 mp _ phase)
      (fun _ _ => major_column_bound x1 mp _ phase')
      (major_partner_total d x1 qx a N γ) (major_model_total d ha (by linarith) β)

end GoldbachReview
end
