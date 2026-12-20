import MajorBudget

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


variable {t : ℝ}

def majorMobius (T : ℝ) (s : ℕ) : ℂ :=
  ∑ h ∈ Icc 1 ⌊T/s⌋₊, ((ArithmeticFunction.moebius h:ℤ):ℂ)

lemma major_mobius_bound (tp : 0 ≤ T) (sp : 0 < s) (q : ℕ) :
    ‖(q:ℂ)*s*majorMobius T s‖ ≤ (q:ℝ)*T := by
  have u : ‖majorMobius T s‖ ≤ T/s := calc
    _ ≤ ∑ _h ∈ Icc 1 ⌊T/s⌋₊, (1:ℝ) := by
      refine norm_sum_le_of_le _ ?_
      intro h _
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=h))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity : 0 < (s:ℝ))).mp u)
    (Nat.cast_nonneg _)

def majorPairAt (X t β : ℝ) (q s a N : ℕ) : ℂ :=
  if h : 0 < q*s then
    let _ : NeZero (q*s) := ⟨h.ne'⟩
    majorPair (Nat.dvd_mul_right q s) a N X (β+t) β
  else 0

def majorContribution (X T t : ℝ) (q s a N : ℕ) : ℂ :=
  (q:ℂ)*s*majorMobius T s *
    ∫ β in -(T/X)..T/X, majorPairAt X t β q s a N * e (-(N:ℝ)*β)

def majorTermBound (X T : ℝ) (q s : ℕ) : ℝ :=
  (2*T^2/X)*((q:ℝ)*majorPairBound X T q s)

lemma major_beta (xp : 0 < X) (tp : 0 ≤ T) (u : |t| ≤ T/(2*X))
    (v : β ∈ Set.uIoc (-(T/X)) (T/X)) :
    |β+t| ≤ 2*T/X ∧ |β| ≤ 2*T/X := by
  rw [Set.uIoc_of_le (by linarith [div_nonneg tp xp.le] : -(T/X) ≤ T/X)] at v
  have r := _root_.abs_le.mpr (show -(T/X) ≤ β ∧ β ≤ T/X from ⟨v.1.le,v.2⟩)
  have d : T/(2*X) = T/X/2 := by ring
  have z : 2*T/X = 2*(T/X) := by ring
  constructor <;> linarith [abs_add_le β t,abs_nonneg β]

theorem major_contribution_bound (x1 : 1 ≤ X) (tp : 0 ≤ T)
    (u : |t| ≤ T/(2*X)) (qp : 0 < q) (qx : (q:ℝ) ≤ 2*X) (sp : 0 < s)
    (ha : a.Coprime q) (N : ℕ) :
    ‖majorContribution X T t q s a N‖ ≤ majorTermBound X T q s := by
  have xp : 0 < X := by linarith
  have h : 0 < q*s := Nat.mul_pos qp sp
  let iq : NeZero q := ⟨qp.ne'⟩
  let im : NeZero (q*s) := ⟨h.ne'⟩
  have m (β : ℝ) (v : β ∈ Set.uIoc (-(T/X)) (T/X)) :
      ‖majorPairAt X t β q s a N * e (-(N:ℝ)*β)‖ ≤ majorPairBound X T q s := by
    rw [norm_mul,norm_e,mul_one,majorPairAt,dite_eq_left h]
    obtain ⟨b,c⟩ := major_beta xp tp u v
    exact major_pair_error (Nat.dvd_mul_right q s) ha x1 qx N b c
  have e := intervalIntegral.norm_integral_le_of_norm_le_const m
  rw [sub_neg_eq_add,abs_of_nonneg (by positivity : 0 ≤ T/X + T/X)] at e
  rw [majorContribution,norm_mul]
  refine (mul_le_mul (major_mobius_bound tp sp q) e (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold majorTermBound
  ring

end GoldbachReview
end
