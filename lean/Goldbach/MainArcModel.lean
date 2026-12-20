import MainArcConvolution

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}


def mainArcWave (X β : ℝ) : ℂ := ∫ y in (0:ℝ)..2*X, e (β*y)

def mainArcKernel (X t : ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  mainArcWave X (β+t) * mainArcWave X β * e (-(N:ℝ)*β)

def mainArcIntegral (X T t : ℝ) (N : ℕ) : ℂ :=
  ∫ β in -(T/X)..T/X, mainArcKernel X t N β

lemma mainArcWave_continuous (X : ℝ) : Continuous (mainArcWave X) := by
  have h : Continuous (fun p : ℝ × ℝ => e (p.1*p.2)) := by unfold e; fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun β t : ℝ => e (β*t)) h 0 (2*X)

lemma mainArcKernel_continuous (X t : ℝ) (N : ℕ) : Continuous (mainArcKernel X t N) :=
  (((mainArcWave_continuous X).comp (continuous_id'.add continuous_const)).mul
    (mainArcWave_continuous X)).mul (major_wave_cont (-(N:ℝ)))

def mainArcProduct (f : ℝ → ℝ → ℕ → ℕ → ℂ) (X t β : ℝ) (q s a N : ℕ) : ℂ :=
  if h : 0 < q*s then
    let _ : NeZero (q*s) := ⟨h.ne'⟩
    ∑ r ∈ majorLifts (Nat.dvd_mul_right q s) a,
      f (2*X) (β+t) (q*s) r.val * f (2*X) β (q*s) ((N:ZMod (q*s))-r).val
  else 0

lemma mainArcProduct_sub (X t β : ℝ) (q s a N : ℕ) :
    mainArcProduct majorColumn X t β q s a N - mainArcProduct majorModel X t β q s a N =
    majorPairAt X t β q s a N := by
  by_cases h : 0 < q*s <;> simp [mainArcProduct,majorPairAt,majorPair,h,sum_sub_distrib]


lemma mainArcModel_sum [NeZero q] [NeZero m] (d : q ∣ m)
    (ha : admissible N q a) (ev : Even N) (X β γ : ℝ) :
    (∑ r ∈ majorLifts d a, majorModel (2*X) β m r.val *
      majorModel (2*X) γ m ((N:ZMod m)-r).val) =
    ((admissibleCount N m:ℂ) / admissibleCount N q / (m.totient:ℂ)^2) *
      (mainArcWave X β * mainArcWave X γ) := by
  have h := congrArg (fun t : ℝ => (t:ℂ)) (major_both_count d ha ev)
  simp only [Complex.ofReal_natCast,Complex.ofReal_div] at h
  rw [← h]
  calc
    _ = ∑ _r ∈ majorBoth d a N, ((m.totient:ℂ)⁻¹ * mainArcWave X β) *
        ((m.totient:ℂ)⁻¹ * mainArcWave X γ) := by
      rw [majorBoth,sum_filter]
      refine sum_congr rfl fun r _ => ?_
      unfold majorModel majorDensity mainArcWave
      split_ifs <;> first | solve | simp | tauto
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring


lemma mainArcProduct_model (hq : 0 < q) (hs : 0 < s) (ha : admissible N q a)
    (ev : Even N) (X t β : ℝ) :
    mainArcProduct majorModel X t β q s a N * e (-(N:ℝ)*β) =
    (admissibleCount N (q*s):ℂ) / admissibleCount N q / ((q*s).totient:ℂ)^2 *
      mainArcKernel X t N β := by
  have h := Nat.mul_pos hq hs
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero (q*s) := ⟨h.ne'⟩
  rw [mainArcProduct, dite_eq_left h]
  rw [mainArcModel_sum (Nat.dvd_mul_right q s) ha ev, mul_assoc, mainArcKernel]

def mainArcDiscrete (X T t : ℝ) (q a N : ℕ) : ℂ :=
  ∑ s ∈ Icc 1 ⌊T⌋₊, (q:ℂ)*s*majorMobius T s *
    ∫ β in -(T/X)..T/X, mainArcProduct majorColumn X t β q s a N * e (-(N:ℝ)*β)

theorem mainArcDiscrete_eq (hq : 0 < q) (ha : admissible N q a) (ev : Even N)
    (X T t : ℝ) :
    mainArcDiscrete X T t q a N =
      majorReplacement X T t q a N + mainArcFinite N q T * mainArcIntegral X T t N := by
  rw [mainArcDiscrete,majorReplacement, ← mainArc_four hq ev T,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  let D := (admissibleCount N (q*s):ℂ) / admissibleCount N q / ((q*s).totient:ℂ)^2
  have eq (β : ℝ) : mainArcProduct majorColumn X t β q s a N * e (-(N:ℝ)*β) =
      majorPairAt X t β q s a N * e (-(N:ℝ)*β) + D * mainArcKernel X t N β := by
    rw [sub_eq_iff_eq_add.mp (mainArcProduct_sub X t β q s a N)]
    rw [add_mul,mainArcProduct_model hq (mem_Icc.mp hs).1 ha ev]
  simp_rw [eq]
  rw [intervalIntegral.integral_add (g:=fun β => D * mainArcKernel X t N β) (major_pair_interval X T t q s a N)
      ((continuous_const.mul (mainArcKernel_continuous X t N)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,mul_add,majorContribution,mainArcP,Nat.cast_mul]
  unfold D mainArcIntegral
  ring

/-- The genuine lifted column sums against the truncated integral, uniformly for every
    admissible progression and modulation. -/
theorem mainArcDiscrete_estimate (tp : 0 ≤ θ) (tu : θ < 1/2) (pp : 0 ≤ P)
    (bp : 0 ≤ b) (ap : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, let T := log X^P;
    (∀ q ∈ moduli X θ, 0 ≤ majorReplacementBound X T q ∧
      ∀ (a N : ℕ) (t : ℝ), admissible N q a → Even N → |t| ≤ T/(2*X) →
        ‖mainArcDiscrete X T t q a N - mainArcFinite N q T * mainArcIntegral X T t N‖ ≤
          majorReplacementBound X T q) ∧
    (∑ q ∈ moduli X θ, tau q^b * majorReplacementBound X T q) ≤ X/log X^A := by
  filter_upwards [major_replacement tp tu pp bp ap] with X hx
  refine ⟨fun q hq => ⟨(hx.1 q hq).1, ?_⟩,hx.2⟩
  intro a N t ha ev h
  rw [mainArcDiscrete_eq (mem_Icc.mp hq).1 ha ev,add_sub_cancel_right]
  exact (hx.1 q hq).2 a N t ha.2.1 h

end GoldbachReview
end
