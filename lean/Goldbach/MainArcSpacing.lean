import MainArcRows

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


abbrev MainArcIndex := Σ _ : ℕ, ℕ

def mainArcList (q : ℕ) (T : ℝ) : Finset MainArcIndex :=
  (Icc 1 ⌊T⌋₊).sigma (fun l => (range (q*l)).filter fun c => c.Coprime l)

def mainArcPatch (q : ℕ) (R : ℝ) (i : MainArcIndex) :=
  Set.Icc (-R + i.2/(q*i.1:ℕ)) (R + i.2/(q*i.1:ℕ))

lemma mainArcList_mem (ht : 1 ≤ T) :
    (⟨l,c⟩ : MainArcIndex) ∈ mainArcList q T ↔
      (1 ≤ l ∧ (l:ℝ) ≤ T) ∧ c < q*l ∧ c.Coprime l := by
  simp only [mainArcList,mem_sigma,mem_filter,mem_range,mem_Icc,
    Nat.le_floor_iff (by linarith : 0 ≤ T)]

lemma mainArcSpacing (hr : 0 ≤ R) (ht : 1 ≤ T)
    (hu : 2*R*q*T*T < 1) (hl : (l:ℝ) ≤ T) (hk : (k:ℝ) ≤ T) :
    2*R*q*l*k < 1 :=
  lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity))
    hk (by positivity) (by have : 0 ≤ T := zero_le_one.trans ht; positivity)) hu

lemma mainArcPatch_unique (hq : 0 < q) (hr : 0 ≤ R) (ht : 1 ≤ T)
    (hu : 2*R*q*T*T < 1) (hl : (⟨l,c⟩ : MainArcIndex) ∈ mainArcList q T)
    (hk : (⟨k,d⟩ : MainArcIndex) ∈ mainArcList q T)
    (hx : x ∈ mainArcPatch q R ⟨l,c⟩) (hy : x ∈ mainArcPatch q R ⟨k,d⟩) :
    (⟨l,c⟩ : MainArcIndex) = ⟨k,d⟩ := by
  obtain ⟨⟨lp,lt'⟩,_,lc⟩ := (mainArcList_mem ht).mp hl
  obtain ⟨⟨kp,kt⟩,_,kd⟩ := (mainArcList_mem ht).mp hk
  have hsmall := mainArcSpacing hr ht hu lt' kt
  have hp : 0 < (q:ℝ)*l*k := by positivity
  have he : (c:ℝ)*k - d*l =
      (c/(q*l:ℕ) - d/(q*k:ℕ)) * ((q:ℝ)*l*k) := by
    push_cast
    field_simp
  simp only [mainArcPatch,Set.mem_Icc] at hx hy
  have ha : |(c:ℝ)*k - d*l| < 1 := by
    rw [he,abs_mul,abs_of_pos hp]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (_root_.abs_le.mpr (show -(2*R) ≤ c/(q*l:ℕ) - d/(q*k:ℕ) ∧
        c/(q*l:ℕ) - d/(q*k:ℕ) ≤ 2*R by constructor <;> linarith)) hp.le) ?_
    convert hsmall using 1
    ring
  obtain ⟨u,v⟩ := _root_.abs_lt.mp ha
  have e : c*k = d*l := by
    have h1 : c*k < d*l + 1 := by exact_mod_cast (show (c:ℝ)*k < d*l + 1 by linarith)
    have h2 : d*l < c*k + 1 := by exact_mod_cast (show (d:ℝ)*l < c*k + 1 by linarith)
    omega
  have h1 := lc.symm.dvd_of_dvd_mul_left (e.symm ▸ Nat.dvd_mul_left l d : l ∣ c*k)
  have h2 := kd.symm.dvd_of_dvd_mul_left (e ▸ Nat.dvd_mul_left k c : k ∣ d*l)
  have eql := Nat.dvd_antisymm h1 h2
  subst k
  rw [Nat.eq_of_mul_eq_mul_right lp e]

lemma mainArcPatch_subset (hq : 0 < q) (hr : 0 ≤ R) (ht : 1 ≤ T)
    (hu : 2*R*q*T*T < 1) {i : MainArcIndex} (hi : i ∈ mainArcList q T) :
    mainArcPatch q R i ⊆ Set.Ico (-R) (-R+1) := by
  obtain ⟨l,c⟩ := i
  obtain ⟨⟨lp,lt'⟩,cl,_⟩ := (mainArcList_mem ht).mp hi
  have h := mainArcSpacing hr ht hu lt' (k:=1) (by simpa)
  norm_num at h
  have h1 : (c:ℝ)+1 ≤ (q*l:ℕ) := by exact_mod_cast cl
  have h2 : (c:ℝ)/(q*l:ℕ) < 1 - 2*R := by
    rw [div_lt_iff₀ (by positivity : 0 < ((q*l:ℕ):ℝ))]
    push_cast at h1 ⊢
    linarith
  intro x hx
  simp only [mainArcPatch,Set.mem_Icc] at hx
  exact ⟨by linarith [show 0 ≤ (c:ℝ)/(q*l:ℕ) by positivity],by linarith⟩

end GoldbachReview
end
