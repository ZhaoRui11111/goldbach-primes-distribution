import MainArcCenters

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}


lemma mainArcDiagonal (i N k : ℕ) (hN : N ≤ k) (F : ℕ → ℂ) (h0 : F 0 = 0) :
    (∑ j ∈ Icc 1 k, if (i:ℤ)+(j:ℕ)-N=0 then F j else 0) = F (N-i) := by
  by_cases hi : i < N
  · have hj : N-i ∈ Icc 1 k := mem_Icc.mpr (by omega)
    rw [sum_eq_single_of_mem (N-i) hj (fun j _ hj => ite_eq_right (by omega))]
    exact ite_eq_left (by omega)
  · rw [Nat.sub_eq_zero_of_le (by omega),h0]
    exact sum_eq_zero fun j hj => ite_eq_right (by have := (mem_Icc.mp hj).1; omega)

def mainArcFourierPair (N : ℕ) (t : ℝ) (i j : ℕ) (x : ℝ) : ℂ :=
  (Λ i:ℂ) * (Λ j:ℂ) * e (t*i) * e (((i:ℤ)+j-N:ℤ)*x)

lemma mainArcDensity_fourier (X t x : ℝ) (q a N : ℕ) :
    mainArcDensity X t q a N x =
    ∑ i ∈ Icc 1 ⌊2*X⌋₊ with i ≡ a [MOD q], ∑ j ∈ Icc 1 ⌊2*X⌋₊,
      mainArcFourierPair N t i j x := by
  rw [mainArcDensity,majorColumn,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold mainArcSeq mainArcFourierPair
  have h : (x+t)*i + x*j + -(N:ℝ)*x = t*i + ((i:ℤ)+j-N:ℤ)*x := by push_cast; ring
  have he := congrArg e h
  simp only [e_add] at he
  linear_combination (Λ i:ℂ) * (Λ j:ℂ) * he

theorem mainArcFull (hN : N ≤ ⌊2*X⌋₊) (q a : ℕ) (t c : ℝ) :
    (∫ x in c..(c+1), mainArcDensity X t q a N x) = fullLambda N q a t := by
  let u := Icc 1 ⌊2*X⌋₊
  have hp (i j : ℕ) : Continuous (mainArcFourierPair N t i j) := by
    unfold mainArcFourierPair e; fun_prop
  have hs (i : ℕ) : Continuous (fun x => ∑ j ∈ u, mainArcFourierPair N t i j x) :=
    continuous_finsetSum u fun j _ => hp i j
  simp_rw [mainArcDensity_fourier]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hs i).intervalIntegrable _ _),fullLambda]
  calc
    _ = ∑ i ∈ u with i ≡ a [MOD q], (Λ i:ℂ) * (Λ (N-i):ℂ) * e (t*i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hp i j).intervalIntegrable _ _)]
      simp only [mainArcFourierPair,intervalIntegral.integral_const_mul,wave_orth,mul_ite,mul_one,mul_zero]
      exact mainArcDiagonal i N _ hN (fun j => (Λ i:ℂ) * (Λ j:ℂ) * e (t*i)) (by simp)
    _ = _ := by
      symm
      refine sum_subset (filter_subset_filter _ (Icc_subset_Icc_right hN)) ?_
      intro i hi h
      have hn : N ≤ i := by
        by_contra! hlt
        exact h (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,hlt.le⟩,
          (mem_filter.mp hi).2⟩)
      simp [Nat.sub_eq_zero_of_le hn]

end GoldbachReview
end
