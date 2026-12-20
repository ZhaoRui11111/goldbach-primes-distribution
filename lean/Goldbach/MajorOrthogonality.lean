import MajorReplacement

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.AnalyticTools.Summation
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {q l h s N : ℕ}


lemma major_sum_std (N : ℕ) [NeZero N] (z : ℤ) :
    (∑ a ∈ range N, e ((a:ℝ)*z/N)) = ∑ a : ZMod N, ZMod.stdAddChar (a*(z:ZMod N)) := by
  refine sum_bij (fun a _ => (a:ZMod N)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a ha b hb eq
    have d := congrArg ZMod.val eq
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.mod_eq_of_lt (mem_range.mp hb)] at d
  · intro a _
    exact ⟨a.val,mem_range.mpr a.val_lt,ZMod.natCast_zmod_val _⟩
  · intro a _
    have d := ZMod.stdAddChar_coe (N:=N) ((a:ℤ)*z)
    unfold e
    push_cast at d ⊢
    rw [d]
    congr 1
    ring

theorem major_integer_orthogonality (p : 0 < N) (z : ℤ) :
    (∑ a ∈ range N, e ((a:ℝ)*z/N)) = if (N:ℤ) ∣ z then (N:ℂ) else 0 := by
  let inst : NeZero N := ⟨p.ne'⟩
  rw [major_sum_std N z,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N),ZMod.card]
  by_cases d : (N:ℤ) ∣ z <;> simp [ZMod.intCast_zmod_eq_zero_iff_dvd,d]

lemma major_mobius_indicator (lp : 0 < l) (a : ℕ) :
    (∑ h ∈ l.divisors with h ∣ a, (μ h:ℂ)) = if a.Coprime l then 1 else 0 := by
  have same : l.divisors.filter (fun h => h ∣ a) = (a.gcd l).divisors := by
    ext h
    have p := Nat.gcd_pos_of_pos_right a lp
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,lp.ne',p.ne',
      ne_eq,not_false_eq_true,true_and,and_comm]
  have hs := congrArg (fun f : ArithmeticFunction ℂ => f (a.gcd l))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℂ))
  change ((μ : ArithmeticFunction ℂ) * ζ) (a.gcd l) =
    (1 : ArithmeticFunction ℂ) (a.gcd l) at hs
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hs
  rw [same]
  exact hs

lemma major_center_restrict (hp : 0 < h) (s : ℕ) (z : ℤ) :
    (∑ a ∈ range (h*s) with h ∣ a, e ((a:ℝ)*z/(h*s:ℕ))) =
      ∑ u ∈ range s, e ((u:ℝ)*z/s) := by
  symm
  refine sum_bij (fun u _ => h*u) ?_ ?_ ?_ ?_
  · intro u hu
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hu) hp),
      Nat.dvd_mul_right h u⟩
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left hp eq
  · intro a ha
    obtain ⟨m,u,k⟩ := mem_filter.mp ha
    subst a
    exact ⟨u,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp m)),rfl⟩
  · intro u _
    push_cast
    field_simp

end GoldbachReview
end
