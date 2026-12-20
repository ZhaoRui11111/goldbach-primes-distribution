import MainArcSpacing

set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Filter Finset
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
namespace GoldbachReview

open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory

variable {q a N m s : ℕ} {X T t θ b A P : ℝ}

variable {R x : ℝ} {l k c d : ℕ}


def mainArcUnion (q : ℕ) (T R : ℝ) : Set ℝ :=
  ⋃ i ∈ mainArcList q T, mainArcPatch q R i

lemma mainArcReduce (hq : 0 < q) (ht : 1 ≤ T) (lp : 1 ≤ l) (lt' : (l:ℝ) ≤ T)
    (cl : c < q*l) (hx : |x - (c:ℝ)/(q*l:ℕ)| ≤ R) :
    x ∈ mainArcUnion q T R := by
  let g := c.gcd l
  have gp : 0 < g := Nat.gcd_pos_of_pos_right c lp
  have h₁ : c/g*g = c := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h₂ : l/g*g = l := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hp : 1 ≤ l/g := Nat.div_pos (Nat.le_of_dvd lp (Nat.gcd_dvd_right c l)) gp
  have he : (c:ℝ)/(q*l:ℕ) = ((c/g:ℕ):ℝ)/(q*(l/g):ℕ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (show c * (q*(l/g)) = c/g * (q*l) by
      calc
        _ = (c/g*g) * (q*(l/g)) := congrArg (· * (q*(l/g))) h₁.symm
        _ = c/g * (q*(l/g*g)) := by ring
        _ = _ := by rw [h₂])
  rw [he] at hx
  refine Set.mem_iUnion₂.mpr ⟨⟨l/g,c/g⟩,(mainArcList_mem ht).mpr
    ⟨⟨hp,(Nat.cast_le.mpr (Nat.div_le_self _ _)).trans lt'⟩,?_,
      Nat.coprime_div_gcd_div_gcd gp⟩,?_⟩
  · rw [Nat.div_lt_iff_lt_mul gp,mul_assoc,h₂]
    exact cl
  · simp only [mainArcPatch,Set.mem_Icc]
    obtain ⟨u,v⟩ := _root_.abs_le.mp hx
    constructor <;> linarith


lemma mainArcCover (hq : 0 < q) (hr : 0 ≤ R) (ht : 1 ≤ T)
    (hu : 2*R*q*T*T < 1) (hx : x ∈ Set.Ico (-R) (-R+1))
    (hn : x ∉ minorAway q T R) : x ∈ mainArcUnion q T R := by
  change ¬ ∀ l : ℕ, 1 ≤ l → (l:ℝ) ≤ T → ∀ h : ℤ, R < |x - (h:ℝ)/(q*l)| at hn
  push Not at hn
  obtain ⟨l,lp,lt',h,v⟩ := hn
  have hq' : 0 < (q:ℝ)*l := by positivity
  obtain ⟨ha,hb⟩ := _root_.abs_le.mp v
  obtain ⟨lo,up⟩ := hx
  have h1 : -1 < (h:ℝ) := by
    have h2 := mainArcSpacing hr ht hu lt' (k:=1) (by simpa)
    norm_num at h2
    have h3 := (le_div_iff₀ hq').mp (show -(2*R) ≤ (h:ℝ)/(q*l) by linarith)
    linarith
  have h2 : (h:ℝ) < (q*l:ℕ) := by
    push_cast
    have h3 := (div_lt_iff₀ hq').mp (show (h:ℝ)/(q*l) < 1 by linarith)
    linarith
  have h3 : (-1:ℤ) < h := by exact_mod_cast h1
  have h4 : h < (q*l:ℕ) := by exact_mod_cast h2
  have h5 : (h.toNat:ℝ) = h := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ h by omega)
  refine mainArcReduce hq ht lp lt' (c:=h.toNat) (by omega) ?_
  rw [h5,Nat.cast_mul]
  exact v

lemma mainArcUnion_iff (hq : 0 < q) (hr : 0 ≤ R) (ht : 1 ≤ T)
    (hu : 2*R*q*T*T < 1) :
    x ∈ mainArcUnion q T R ↔ x ∈ Set.Ico (-R) (-R+1) ∧ x ∉ minorAway q T R := by
  refine ⟨fun h => ?_,fun h => mainArcCover hq hr ht hu h.1 h.2⟩
  obtain ⟨⟨l,c⟩,hl,hx⟩ := Set.mem_iUnion₂.mp h
  refine ⟨mainArcPatch_subset hq hr ht hu hl hx,fun hm => ?_⟩
  obtain ⟨lp,lt'⟩ := ((mainArcList_mem ht).mp hl).1
  have s := hm l lp lt' c
  simp only [mainArcPatch,Set.mem_Icc,Nat.cast_mul] at hx
  rw [Int.cast_natCast] at s
  exact (not_le.mpr s) (_root_.abs_le.mpr (by constructor <;> linarith))

end GoldbachReview
end
