import MainArcFull

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}


lemma mainArcSeq_sum (hX : 0 < X) (x : ℝ) :
    (∑ j ∈ Icc 1 ⌊2*X⌋₊, mainArcSeq x j) = (X:ℂ) * primeWave X x := by
  rw [primeWave_eq,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hX.ne')]
  exact sum_congr rfl fun j _ => by rw [mainArcSeq,mul_comm x]

lemma mainArcSeq_shift (a i j q : ℕ) (x : ℝ) :
    e (-(a:ℝ)*j/q) * mainArcSeq (x+j/(q:ℝ)) i =
      e ((j:ℝ) * ((i:ℤ)-a:ℤ) / q) * mainArcSeq x i := by
  have h : -(a:ℝ)*j/q + (x+j/(q:ℝ))*i =
      (j:ℝ) * ((i:ℤ)-a:ℤ) / q + x*i := by push_cast; ring
  have he := congrArg e h
  rw [e_add,e_add] at he
  unfold mainArcSeq
  linear_combination (Λ i:ℂ) * he

lemma mainArcColumn_fourier (hq : 0 < q) (hX : 0 < X) (a : ℕ) (x t : ℝ) :
    (∑ j ∈ range q, e (-(a:ℝ)*j/q) * ((X:ℂ) * primeWave X (x + j/(q:ℝ) + t))) =
      (q:ℂ) * majorColumn (2*X) (x+t) q a := by
  simp_rw [← mainArcSeq_sum hX]
  simp only [mul_sum]
  rw [sum_comm,majorColumn,sum_filter,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hs (j : ℕ) : x + j/(q:ℝ) + t = x + t + j/(q:ℝ) := by ring
  simp_rw [hs, mainArcSeq_shift]
  rw [← sum_mul, major_integer_orthogonality hq]
  have d : (q:ℤ) ∣ (i:ℤ)-a ↔ i ≡ a [MOD q] :=
    Nat.modEq_iff_dvd.symm.trans ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  simp only [d,mainArcSeq,ite_mul,mul_ite,zero_mul,mul_zero]

/-- The inverse finite Fourier transform has exactly one factor of 1/q.
    The normalization of each primeWave costs one factor of X. -/
theorem mainArcDensity_normalized (hq : 0 < q) (hX : 0 < X) (a N : ℕ) (x t : ℝ) :
    mainArcDensity X t q a N x = (X:ℂ)^2 / q *
      ∑ j ∈ range q, e (-(a:ℝ)*j/q) * (primeWave X x *
        primeWave X (x+j/(q:ℝ)+t) * e (-(N:ℝ)*x)) := by
  have hq' : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [mainArcDensity, mainArcSeq_sum hX,div_mul_eq_mul_div,eq_div_iff hq']
  calc
    _ = ((q:ℂ) * majorColumn (2*X) (x+t) q a) *
        ((X:ℂ) * primeWave X x * e (-(N:ℝ)*x)) := by ring
    _ = _ := by
      rw [← mainArcColumn_fourier hq hX,sum_mul,mul_sum]
      exact sum_congr rfl fun j _ => by ring

end GoldbachReview
end
