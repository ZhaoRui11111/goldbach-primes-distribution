import CircleParts

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset

namespace GoldbachReview


open Real
open scoped Classical ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section
open LixiangAnalyticNumberTheory.SieveMethods
open LixiangAnalyticNumberTheory.DirichletLFunctions

open MeasureTheory

open Filter


variable {X G B δ θ ν σ A C : ℝ}

def circleChosen (X G B σ : ℝ) := circlePart arcChosenSum X (primeWidth X G) B σ
def circleOther (X G B σ : ℝ) := circlePart arcOtherSum X (primeWidth X G) B σ

/-- Simultaneous estimates on the actual prime polynomial and one common choice
    of coefficients. No kernel bounds or distribution estimates are hypotheses. -/
theorem improvedCircle (g : 0 ≤ G) (t : θ < 1/2) :
    ∃ B ν δ σ A C : ℝ, 0 < B ∧ max θ (2/5) < ν ∧ ν < 1/2 ∧ θ < (ν+θ)/2 ∧
      0 < δ ∧ 0 < σ ∧ 1 ≤ A ∧ 0 ≤ C ∧
      ∀ᶠ X : ℝ in atTop, GaussReduction X G B δ θ ν σ A C ∧
        ∃ b : ℝ → ℝ, (∀ x, 0 ≤ b x) ∧
        IntegrableOn (fun x => b x^2) (Set.Ioc 0 1) ∧
        X*(∫ x in Set.Ioc (0:ℝ) 1, b x^2) ≤ 18 * log X^(-G-10) ∧
        ∀ x ∈ Set.Ioc (0:ℝ) 1,
          ‖primeWave X x‖ ≤ b x + circleChosen X G B σ x + circleOther X G B σ x := by
  obtain ⟨B,bp,p⟩ := gauss_high g
  obtain ⟨ν,δ,σ,A,C,h,n,v,dp,sp,ap,cp,j⟩ := improvedGauss g bp.le t
  refine ⟨B,ν,δ,σ,A,C,bp,h,n,v,dp,sp,ap,cp,?_⟩
  filter_upwards [j,p,gauss_tiny g bp.le] with X r hh sh
  obtain ⟨H,ih,th,bh⟩ := hh
  obtain ⟨S,is',ts,bs⟩ := sh
  have pos (x : ℝ) (hx : x ∈ Set.Ioc (0:ℝ) 1) : 0 ≤ H x ∧ 0 ≤ S x := by
    obtain ⟨q,a,i,inst,hp,_,u,_⟩ := r.cover ⟨hx.1.le,hx.2⟩
    exact ⟨(sq_nonneg _).trans (th x hx q a i hp u),(sq_nonneg _).trans (ts x hx q a i hp u)⟩
  obtain ⟨b,nn,ib,cb,f⟩ := circle_error r H S ih is' (fun x hx => (pos x hx).1)
    (fun x hx => (pos x hx).2) bh bs
  refine ⟨r,b,nn,ib,cb,?_⟩
  intro x hx
  have m : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  obtain ⟨q,a,i,inst,hp,_,u,d⟩ := r.cover m
  unfold circleChosen circleOther
  rw [circlePart_on _ r.scale m hp u,circlePart_on _ r.scale m hp u,add_assoc]
  exact le_trans d (add_le_add_left (f x hx _ _ (th x hx q a i hp u) (ts x hx q a i hp u)) _)


end
end GoldbachReview
