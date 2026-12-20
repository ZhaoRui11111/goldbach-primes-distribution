import ArcFourthTail
import ArcOffset

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

open Real
variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}


variable {w : ℝ → ℂ} {W D t C : ℝ} {j : ℤ}


/-- A fixed window threshold. -/
def arcEdge := 64*2*3072*exp 64

lemma arcEdge_pos : 0 < arcEdge := by unfold arcEdge; positivity

lemma arcEdge_bound (xp : 0 < X) (wp : 0 ≤ W) (upper : W ≤ 3072*X) (off : |t| ≤ 2*F) :
    64*|t*(W/X)| * exp 64 ≤ arcEdge * F := by
  have h := (div_le_iff₀ xp).mpr upper
  rw [abs_mul,abs_of_nonneg (div_nonneg wp xp.le)]
  have p := mul_le_mul off h (div_nonneg wp xp.le) ((abs_nonneg _).trans off)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 64))
    (exp_pos _).le).trans_eq (by unfold arcEdge; ring)

theorem arcKernel_band (hw : ContDiff ℝ ∞ w) (p : ArcTwo (arcShift w X W) D)
    (xp : 0 < X) (wp : 0 ≤ W) (upper : W ≤ 3072*X) (off : |t| ≤ 2*F)
    (high : 1 + arcEdge*F ≤ |(j:ℝ)|) :
    ‖arcKernel hw X W j t‖ ≤ 2^67*D / (j:ℝ)^2 := by
  have a := arcEdge_bound xp wp upper off
  have b := arcEdge_pos
  have fp : 0 ≤ F := by linarith [abs_nonneg t]
  exact arcKernel_high hw p (by nlinarith) (by linarith)

def arcLowCost (D : ℝ) := (2^69 + 4*(2+arcEdge)^2) * D

theorem arcKernel_low (hw : ContDiff ℝ ∞ w) (p : ArcTwo (arcShift w X W) D)
    (xp : 0 < X) (wp : 0 ≤ W) (upper : W ≤ 3072*X)
    (off : t ∈ Set.Icc (-2:ℝ) 2) :
    ‖arcKernel hw X W j t‖ ≤ arcLowCost D / heightWeight j := by
  have dp := (norm_nonneg _).trans (p.bounds 4 (by constructor <;> norm_num)).1
  apply (le_div_iff₀ (by unfold heightWeight; positivity)).mpr
  rcases le_total (1 + arcEdge) |(j:ℝ)| with ge | le
  · have h : 1+arcEdge*1 ≤ |(j:ℝ)| := by simpa using ge
    have b := arcKernel_band hw p xp wp upper
      (show |t| ≤ 2*1 by simpa using (_root_.abs_le.mpr off)) h
    have a : 1 ≤ |(j:ℝ)| := by linarith [arcEdge_pos]
    have r : heightWeight j ≤ (j:ℝ)^2 * 4 := by
      unfold heightWeight
      nlinarith [sq_abs (j:ℝ),sq_nonneg (1-|(j:ℝ)|)]
    have u := (le_div_iff₀ (by rw [← sq_abs]; exact pow_pos (zero_lt_one.trans_le a) 2)).mp b
    refine (mul_le_mul_of_nonneg_left r (norm_nonneg _)).trans ?_
    rw [← mul_assoc,arcLowCost,add_mul]
    exact (mul_le_mul_of_nonneg_right u (by norm_num : (0:ℝ) ≤ 4)).trans
      ((show 2^67*D*4 = 2^69*D by ring).le.trans (le_add_of_nonneg_right (by positivity)))
  · rw [arcKernel_osc]
    have v := arc_plain (v:=fun x => LixiangAnalyticNumberTheory.SieveMethods.e (arcPhase j
      (t*(W/X)) x)) dp (fun _ hx => (p.bounds _ hx).1)
      (fun _ => LixiangAnalyticNumberTheory.SieveMethods.norm_e _)
    have l : heightWeight j ≤ (2+arcEdge)^2 :=
      pow_le_pow_left₀ (by positivity : 0 ≤ 1+|(j:ℝ)|) (by linarith) 2
    rw [arcLowCost,add_mul]
    exact (mul_le_mul v l (by unfold heightWeight; positivity) (by positivity)).trans
      ((show 4*D*(2+arcEdge)^2 = 4*(2+arcEdge)^2*D by ring).le.trans
        (le_add_of_nonneg_left (by positivity)))

theorem BoxSelection.arc_unit (b : BoxSelection s k a hc X 1 B δ θ ν σ A C)
    (xp : 1 < X) (hw : ContDiff ℝ ∞ w) (p : ArcTwo (arcShift w X (volumeScale s k)) D)
    (upper : volumeScale s k ≤ 3072*X) :
    arcRestTotal s k a hc X 1 B σ (arcKernel hw X (volumeScale s k))
      (volume.restrict (Set.Icc (-2:ℝ) 2)) ≤
      arcLoss X (4*arcLowCost D^4) * (log X ^ C * X^(-(ν+θ)/2)) := by
  refine b.arc_small xp ?_ (fun _ _ ht => arcKernel_low hw p (by linarith)
    (zero_le_one.trans (volume_one _ _)) upper ht)
  intro j
  have cp := packet_continuous hw X (volumeScale s k) {j} (fun _ => 1) ⟨1,1⟩
  have e : sourcePacket hw X (volumeScale s k) {j} (fun _ => 1) ⟨1,1⟩ =
      arcKernel hw X (volumeScale s k) j := by
    funext t
    simp [sourcePacket]
  rw [e] at cp
  exact cp.continuousOn

end
end GoldbachReview
