import ArcFourthIntegral

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical ComplexConjugate Pointwise ContDiff
open MeasureTheory

namespace GoldbachReview
noncomputable section

set_option maxRecDepth 4000
open Real
variable {f q J : ℕ} {s : Finset ℕ} {k : ℕ → ℕ} {a : ℕ → ArithmeticFunction ℝ}
  {c : Cutoff} {hc : ContDiff ℝ ∞ c.g}
  {X F δ θ ν σ B A H : ℝ} {u : Indices s}
  {g : Sample f → ℂ} {K : ℤ → ℝ → ℂ} {μ : Measure ℝ}


def arcCharge (s : Finset ℕ) (k : ℕ → ℕ) (a : ℕ → ArithmeticFunction ℝ)
    (c : Cutoff) (X : ℝ) (q : ℕ) (g : Sample f → ℂ) (z : Sample f) :=
  boxCoeff s k a c X z * g z / (q.totient : ℂ)

lemma arc_normalize {p f q X F V H Y R : ℝ} (p₁ : 0 < p) (f₁ : 0 < f) (q₁ : 0 < q)
    (xp : 0 < X) (fp : 0 < F) (vp : 0 < V) :
    p * (1024*V/X * √f / p)^4 * (H/F) * (Y*R^2 * heightCost) =
      (q/p)^3 * (f/q)^3 * (1024^4*heightCost*H) *
        (Y/(X^2/V^2) * (R^2/(f*F*(X^2/V^2)))) := by
  rw [div_pow,mul_pow,show (√f)^4 = f^2 by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt f₁.le]]
  field_simp

variable [NeZero f]

lemma BoxOutcome.arc_charge (r : BoxOutcome f J s k a hc X (f*F) δ θ ν σ A)
    (xp : 0 < X) (cap : ∀ z ∈ sampleLayer f J s k a hc X u, ‖g z‖ ≤ √f)
    (q : ℕ) (z : Sample f) (hz : z ∈ sampleLayer f J s k a hc X u) :
    ‖arcCharge s k a c X q g z‖ ≤ 1024*(∏ i ∈ s, threshold X u i)/X * √f / q.totient := by
  obtain ⟨p,t,_⟩ := r.layers u ⟨z,hz⟩
  have y := prod_pos p.vpos
  rw [arcCharge,norm_div,norm_mul,Complex.norm_natCast,coeff_norm xp]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine mul_le_mul (div_le_div_of_nonneg_right ?_ xp.le) (cap z hz) (norm_nonneg _) (by positivity)
  refine (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i hi => (t z hz i hi).le)).trans ?_
  rw [prod_mul_distrib,prod_const]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) p.small).trans (by norm_num)) y.le

variable [NeZero q]

/-- Equation (22) before absorbing q/φ(q). The hypotheses are precisely the
    four-kernel integral bound H/F and the Gauss sum bound on this layer. -/
theorem BoxOutcome.arc_layer (r : BoxOutcome f J s k a hc X (f*F) δ θ ν σ A)
    (xp : 0 < X) (fp : 0 < F) (d : f ∣ q) (left : u ∈ leftKeys s k X (f*F) σ)
    (h : ArcKernel (sampleLayer f J s k a hc X u) K μ (H/F))
    (cap : ∀ z ∈ sampleLayer f J s k a hc X u, ‖g z‖ ≤ √f) :
    arcFourth d (sampleLayer f J s k a hc X u) (arcCharge s k a c X q g) K μ ≤
    ((q:ℝ)/q.totient)^3 * ((f:ℝ)/q)^3 * (1024^4*heightCost*H) *
      remainderCost s k a hc f J X F σ u := by
  rcases (sampleLayer f J s k a hc X u).eq_empty_or_nonempty with e|ne
  · simp [e,arcFourth,arcWave,remainderCost]
  have p := (r.layers u ne).1
  have v := prod_pos p.vpos
  have t : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  refine (h.fourth d (r.arc_charge xp cap q)).trans_eq ?_
  rw [(radiusFacts ne).2.2.1]
  simp only [remainderCost,left,ite_true,quota]
  exact arc_normalize t (Nat.cast_pos.mpr (NeZero.pos f)) (Nat.cast_pos.mpr (NeZero.pos q)) xp fp v

end
end GoldbachReview
