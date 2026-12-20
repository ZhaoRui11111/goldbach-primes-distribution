import MainArcCover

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


lemma mainArcUnion_integral (hq : 0 < q) (hr : 0 ≤ T/X) (ht : 1 ≤ T)
    (hu : 2*(T/X)*q*T*T < 1) (t : ℝ) (a N : ℕ) :
    (∫ x in mainArcUnion q T (T/X), mainArcDensity X t q a N x) =
      mainArcCenters X T t q a N := by
  have hd : (↑(mainArcList q T) : Set MainArcIndex).PairwiseDisjoint
      (mainArcPatch q (T/X)) := by
    rintro ⟨l,c⟩ hl ⟨k,d⟩ hk hne
    exact Set.disjoint_left.mpr fun _ hx hy =>
      hne (mainArcPatch_unique hq hr ht hu hl hk hx hy)
  rw [mainArcUnion,integral_biUnion_finset (s:=mainArcPatch q (T/X)) (mainArcList q T) (fun _ _ => measurableSet_Icc)
    hd (fun _ _ => (mainArcDensity_continuous X t q a N).integrableOn_Icc)]
  rw [mainArcList,sum_sigma,mainArcCenters]
  refine sum_congr rfl fun l _ => sum_congr rfl fun c _ => ?_
  rw [intervalIntegral.integral_comp_add_right,mainArcPatch,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith)]

lemma mainArcDensity_periodic (X t : ℝ) (q a N : ℕ) :
    Function.Periodic (mainArcDensity X t q a N) 1 := by
  intro x
  simp only [mainArcDensity_fourier,mainArcFourierPair,mul_add,mul_one,e_add_int]

lemma mainArcMinor_periodic (hq : 0 < q) (X T t : ℝ) (a N : ℕ) :
    Function.Periodic ((minorSet X T q).indicator (mainArcDensity X t q a N)) 1 := by
  intro x
  have hu := minor_add_iff (T:=T) (r:=T/X) (x:=x) hq (q:ℤ)
  rw [Int.cast_natCast,div_self (by positivity : (q:ℝ) ≠ 0)] at hu
  by_cases h : x ∈ minorSet X T q
  · have h' : x+1 ∈ minorSet X T q := hu.mpr h
    rw [Set.indicator_of_mem h',Set.indicator_of_mem h,mainArcDensity_periodic X t q a N x]
  · have h' : x+1 ∉ minorSet X T q := mt hu.mp h
    rw [Set.indicator_of_notMem h',Set.indicator_of_notMem h]

def mainArcMinor (X T t : ℝ) (q a N : ℕ) : ℂ :=
  ∫ x in Set.Ioc (0:ℝ) 1 ∩ minorSet X T q, mainArcDensity X t q a N x

lemma mainArcMinor_shift (hq : 0 < q) (X T t r : ℝ) (a N : ℕ) :
    (∫ x in Set.Ico r (r+1) ∩ minorSet X T q, mainArcDensity X t q a N x) =
    mainArcMinor X T t q a N := by
  have h := (mainArcMinor_periodic hq X T t a N).intervalIntegral_add_eq r 0
  rw [zero_add,intervalIntegral.integral_of_le (by linarith : r ≤ r+1),
    intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,minorSet,
    setIntegral_indicator (minor_measurable q T (T/X)),
    setIntegral_indicator (minor_measurable q T (T/X))] at h
  exact h

theorem mainArcSplit (hq : 0 < q) (hr : 0 ≤ T/X) (ht : 1 ≤ T)
    (hu : 2*(T/X)*q*T*T < 1) (hN : N ≤ ⌊2*X⌋₊) (t : ℝ) (a : ℕ) :
    fullLambda N q a t = mainArcCenters X T t q a N + mainArcMinor X T t q a N := by
  let r := -(T/X)
  let u := Set.Ico r (r+1)
  let v := mainArcUnion q T (T/X)
  let w := u ∩ minorSet X T q
  have hd : Disjoint v w :=
    Set.disjoint_left.mpr fun _ hx hy => ((mainArcUnion_iff hq hr ht hu).mp hx).2 hy.2
  have he : u = v ∪ w := by
    ext x
    simp only [Set.mem_union,Set.mem_inter_iff,v,w,mainArcUnion_iff hq hr ht hu,minorSet,u,r]
    tauto
  have hv : v ⊆ u := fun _ hx => ((mainArcUnion_iff hq hr ht hu).mp hx).1
  have hi : IntegrableOn (mainArcDensity X t q a N) u :=
    (mainArcDensity_continuous X t q a N).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [← mainArcFull hN q a t r,intervalIntegral.integral_of_le (by linarith : r ≤ r+1),
    ← integral_Ico_eq_integral_Ioc,← mainArcUnion_integral hq hr ht hu,
    ← mainArcMinor_shift hq X T t r a N]
  change (∫ x in u, mainArcDensity X t q a N x) =
    (∫ x in v, mainArcDensity X t q a N x) + ∫ x in w, mainArcDensity X t q a N x
  rw [he]
  exact setIntegral_union hd (measurableSet_Ico.inter (minor_measurable q T (T/X)))
    (hi.mono_set hv) (hi.mono_set Set.inter_subset_left)

end GoldbachReview
end
