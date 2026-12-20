import MainArcMoment

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}


lemma mainArcLift_pair [NeZero m] (d : q ∣ m) (a N : ℕ) (u : Finset ℕ) (F G : ℕ → ℂ) :
    (∑ r ∈ majorLifts d a,
      (∑ i ∈ u with i ≡ r.val [MOD m], F i) *
      (∑ j ∈ u with j ≡ ((N:ZMod m)-r).val [MOD m], G j)) =
    ∑ i ∈ u with i ≡ a [MOD q], ∑ j ∈ u with ((m:ℤ) ∣ (i:ℤ)+(j:ℕ)-N), F i * G j := by
  have h (i : ℕ) (r : ZMod m) : i ≡ r.val [MOD m] ↔ (i:ZMod m) = r := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  have g (i j : ℕ) :
      (j:ZMod m) = (N:ZMod m) - i ↔ ((m:ℤ) ∣ (i:ℤ)+(j:ℕ)-N) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_add,Int.cast_natCast,
      Int.cast_natCast,Int.cast_natCast]
    constructor <;> intro t <;> linear_combination t
  simp only [sum_filter,h,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]
  simp only [major_lift_test,map_natCast,ZMod.natCast_eq_natCast_iff,g,mul_sum,mul_ite,mul_zero]

def mainArcSeq (β : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n:ℂ) * e (β*n)

lemma mainArcProduct_discrete (hq : 0 < q) (hs : 0 < s) (a N : ℕ) (X t β : ℝ) :
    mainArcProduct majorColumn X t β q s a N =
      ∑ i ∈ Icc 1 ⌊2*X⌋₊ with i ≡ a [MOD q],
        ∑ j ∈ Icc 1 ⌊2*X⌋₊ with ((q*s:ℕ):ℤ) ∣ (i:ℤ)+(j:ℕ)-N,
          mainArcSeq (β+t) i * mainArcSeq β j := by
  have h := Nat.mul_pos hq hs
  let _ : NeZero (q*s) := ⟨h.ne'⟩
  rw [mainArcProduct,dite_eq_left h]
  exact mainArcLift_pair (Nat.dvd_mul_right q s) a N _ (mainArcSeq (β+t)) (mainArcSeq β)

def mainArcDensity (X t : ℝ) (q a N : ℕ) (x : ℝ) : ℂ :=
  majorColumn (2*X) (x+t) q a * (∑ j ∈ Icc 1 ⌊2*X⌋₊, mainArcSeq x j) * e (-(N:ℝ)*x)

lemma mainArcSeq_phase (i j a N m : ℕ) (t β : ℝ) :
    mainArcSeq (β + a/(m:ℝ) + t) i * mainArcSeq (β + a/(m:ℝ)) j *
      e (-(N:ℝ)*(β + a/(m:ℝ))) =
      e ((a:ℝ)*((i:ℤ)+(j:ℕ)-N:ℤ)/m) *
      (mainArcSeq (β+t) i * mainArcSeq β j * e (-(N:ℝ)*β)) := by
  unfold mainArcSeq
  have he : (β + a/(m:ℝ) + t) * i + (β + a/(m:ℝ)) * j + -(N:ℝ) * (β + a/(m:ℝ)) =
      (a:ℝ)*((i:ℤ)+(j:ℕ)-N:ℤ)/m + ((β+t)*i + β*j + -(N:ℝ)*β) := by push_cast; ring
  have hh := congrArg e he
  simp only [e_add] at hh
  linear_combination (ArithmeticFunction.vonMangoldt i:ℂ) *
    (ArithmeticFunction.vonMangoldt j:ℂ) * hh

lemma mainArcComm (u v w : Finset ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ l ∈ u, ∑ i ∈ v, ∑ j ∈ w, F l i j) =
      ∑ i ∈ v, ∑ j ∈ w, ∑ l ∈ u, F l i j := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma mainArcDensity_expand (X t β : ℝ) (q a N l : ℕ) :
    (∑ b ∈ range (q*l) with b.Coprime l,
      mainArcDensity X t q a N (β + b/(q*l:ℕ))) =
    ∑ i ∈ Icc 1 ⌊2*X⌋₊ with i ≡ a [MOD q], ∑ j ∈ Icc 1 ⌊2*X⌋₊,
      majorCenter q l ((i:ℤ)+j-N) * (mainArcSeq (β+t) i * mainArcSeq β j * e (-(N:ℝ)*β)) := by
  have he (x : ℝ) : majorColumn (2*X) (x+t) q a =
      ∑ i ∈ Icc 1 ⌊2*X⌋₊ with i ≡ a [MOD q], mainArcSeq (x+t) i := rfl
  simp only [mainArcDensity,he,sum_mul,mul_sum,mainArcSeq_phase,majorCenter]
  rw [mainArcComm,sum_comm]

theorem mainArcCenters_point (hq : 0 < q) (X T t β : ℝ) (a N : ℕ) :
    (∑ l ∈ Icc 1 ⌊T⌋₊, ∑ b ∈ range (q*l) with b.Coprime l,
      mainArcDensity X t q a N (β + b/(q*l:ℕ))) =
    ∑ s ∈ Icc 1 ⌊T⌋₊, (q:ℂ)*s*majorMobius T s *
      (mainArcProduct majorColumn X t β q s a N * e (-(N:ℝ)*β)) := by
  simp only [mainArcDensity_expand]
  rw [mainArcComm]
  simp only [← sum_mul,major_inversion hq T]
  calc
    _ = ∑ i ∈ Icc 1 ⌊2*X⌋₊ with i ≡ a [MOD q], ∑ j ∈ Icc 1 ⌊2*X⌋₊,
          ∑ s ∈ Icc 1 ⌊T⌋₊, (q:ℂ)*s*majorMobius T s *
            ((if ((q*s:ℕ):ℤ) ∣ (i:ℤ)+j-N then mainArcSeq (β+t) i * mainArcSeq β j else 0)
              * e (-(N:ℝ)*β)) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [sum_filter,sum_mul]
        exact sum_congr rfl fun s _ => by split <;> simp
    _ = _ := by
      rw [← mainArcComm]
      refine sum_congr rfl fun s hs => ?_
      rw [mainArcProduct_discrete hq (mem_Icc.mp hs).1]
      simp only [sum_filter,sum_mul,mul_sum,mul_ite,ite_mul,zero_mul,mul_zero]

end GoldbachReview
end
