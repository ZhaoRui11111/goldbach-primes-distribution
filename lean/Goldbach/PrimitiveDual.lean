import SmoothGrid


set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {p : Poly} {z : Sample q} {F : 𝓢(ℝ, ℂ)}

def mode (z : Sample q) (F : 𝓢(ℝ, ℂ)) (l : ℤ) :=
  shiftedGaussSum (ch z) (l : ZMod q) * (𝓕 F) l

def multiplier (z : Sample q) (s : ℤ) :=
  shiftedGaussSum (ch z) 1 * conj (ch z (s : ZMod q))

def twisted (F : 𝓢(ℝ, ℂ)) (j s : ℤ) (n : ℕ) :=
  (𝓕 F) ((s:ℝ)*n) * e (log n / 32 * j)

def dualCoeff (z : Sample q) (F : 𝓢(ℝ, ℂ)) (s : ℤ) (n : ℕ) :=
  multiplier z s * twisted F z.2 s n

lemma multiplier_norm (prim : (ch z).IsPrimitive) (s : ℤ) :
    ‖multiplier z s‖ ≤ √(q:ℝ) := by
  rw [multiplier, norm_mul, norm_gaussSum_one_of_isPrimitive prim, Complex.norm_conj]
  exact mul_le_of_le_one_right (by positivity) (norm_char_le_one ..)

lemma mode_bound (prim : (ch z).IsPrimitive) (l : ℤ) :
    ‖mode z F l‖ ≤ √(q:ℝ) * ‖(𝓕 F) l‖ := by
  rw [mode, norm_mul, gaussSum_eq_star_mul_of_isPrimitive prim, mul_comm (star _), Complex.star_def]
  exact mul_le_mul_of_nonneg_right (multiplier_norm prim l) (norm_nonneg _)

lemma mode_summable (prim : (ch z).IsPrimitive) :
    Summable (mode z F) :=
  Summable.of_norm_bounded ((fourier_sum F).norm.mul_left (√(q:ℝ))) (mode_bound prim)

theorem zero_mode (prim : (ch z).IsPrimitive) (hq : q ≠ 1) :
    mode z F 0 = 0 := by
  rw [mode, gaussSum_eq_star_mul_of_isPrimitive prim, Int.cast_zero,
    DirichletCharacter.map_zero' _ hq, star_zero, zero_mul,zero_mul]

/-- The log twist goes inside the smooth coefficient, leaving exactly
    the conjugate of the phase in the already verified short moment. -/
theorem mode_signed (prim : (ch z).IsPrimitive) (s : ℤ) (n : ℕ) :
    mode z F (s*n) = dualCoeff z F s n * conj (phase q n z) := by
  have h (x : ℝ) : e x * conj (e x) = 1 := by
    rw [Complex.mul_conj',norm_e]
    norm_num
  rw [mode,gaussSum_eq_star_mul_of_isPrimitive prim]
  simp only [Int.cast_mul, Int.cast_natCast,
    map_mul,Complex.star_def,dualCoeff,multiplier,twisted,phase,wave]
  let u := log n/32*z.2
  calc
    _ = conj (ch z (s:ZMod q)) * conj (ch z (n:ZMod q)) * shiftedGaussSum (ch z) 1 *
        (𝓕 F) ((s:ℝ)*n) * (e u * conj (e u)) := by rw [h,mul_one]
    _ = _ := by unfold u; ring

theorem Grid.split (g : Grid q z.2 p F) (prim : (ch z).IsPrimitive) :
    p.eval z - mode z F 0 =
      (∑' n : ℕ, mode z F ((n:ℤ)+1)) + (∑' n : ℕ, mode z F (-((n:ℤ)+1))) := by
  obtain ⟨pos,neg⟩ := summable_int_iff_summable_nat_and_neg.mp (mode_summable (F:=F) prim)
  have ns : Summable fun n : ℕ => mode z F (-((n:ℤ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr neg
  rw [g.poisson z rfl]
  change (∑' l : ℤ, mode z F l) - _ = _
  rw [tsum_of_nat_of_neg_add_one pos ns, pos.tsum_eq_zero_add]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  abel

/-- Evaluate the Fourier transform as an actual real integral with the
    same sign convention as e(t) = exp(2πit). -/
theorem mode_integral (z : Sample q) (F : 𝓢(ℝ, ℂ)) (l : ℤ) :
    mode z F l = shiftedGaussSum (ch z) (l : ZMod q) *
      ∫ t : ℝ, e (-(t*l)) * F t := by
  rw [mode]
  refine congrArg (fun a : ℂ => shiftedGaussSum (ch z) (l : ZMod q) * a) ?_
  change (𝓕 (F : ℝ → ℂ)) l = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul,e]
  push_cast
  refine congrArg (fun a : ℂ => Complex.exp a * F t) ?_
  ring

end
end GoldbachReview
