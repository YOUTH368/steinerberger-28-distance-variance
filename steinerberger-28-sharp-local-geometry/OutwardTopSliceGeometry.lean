/- SPDX-License-Identifier: MIT -/
import OutwardCompactTopGraph
import OutwardSphereSliceApprox
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped Interval

namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vertical_between_zero_top_mem (K : Set (ℝ × E)) (hc : IsCompact K)
    (hcv : Convex ℝ K) {y:E} (hy : ((0:ℝ),y)∈K)
    {t : ℝ} (ht0 : 0≤t) (ht : t≤top K y) : (t,y)∈K := by
  by_cases h0 : top K y=0
  · have h : t=0 := le_antisymm (h0 ▸ ht) ht0
    simpa only [h] using hy
  have hpos : 0<top K y := lt_of_le_of_ne (ht0.trans ht) (Ne.symm h0)
  let a := t/(top K y)
  have ha : 0≤a := div_nonneg ht0 hpos.le
  have ha1 : a≤1 := (div_le_one hpos).2 ht
  have hm := hcv hy (top_mem K hc y ⟨0,hy⟩) (sub_nonneg.mpr ha1) ha
    (show 1-a+a=1 by ring)
  have heq : (1-a) • ((0:ℝ),y)+a • (top K y,y)=(t,y) := by
    change ((1-a)*0+a*top K y,(1-a)•y+a•y)=(t,y)
    rw [mul_zero,zero_add,←add_smul,show 1-a+a=1 by ring,one_smul]
    unfold a
    rw [div_mul_cancel₀ _ h0]
  rwa [heq] at hm

/-- The half-open interval between the actual sphere top and the body's
actual top lies in their symmetric difference, in either order. -/
theorem vertical_segment_in_symmetric_difference (K : Set (ℝ × E))
    (hc : IsCompact K) (hcv : Convex ℝ K) {y:E}
    (hy : ((0:ℝ),y)∈K) (hy1 : ‖y‖≤1) :
    let s := Real.sqrt (1-‖y‖^2)
    ∀ t∈Ioc (min s (top K y)) (max s (top K y)),
      (t,y)∈(K\ballSquared 1)∪(ballSquared 1\K) := by
  dsimp only
  let s := Real.sqrt (1-‖y‖^2)
  have hA : 0≤1-‖y‖^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg y) hy1 2
    linarith
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2=1-‖y‖^2 := Real.sq_sqrt hA
  have ht0 : 0≤top K y := le_top_of_mem K hc hy
  intro t ht
  change t∈Ioc (min s (top K y)) (max s (top K y)) at ht
  rcases le_total s (top K y) with h | h
  · rw [min_eq_left h,max_eq_right h] at ht
    apply Or.inl
    refine ⟨vertical_between_zero_top_mem K hc hcv hy (hs0.trans ht.1.le) ht.2,?_⟩
    intro hb
    change t^2+‖y‖^2≤(1:ℝ)^2 at hb
    have hsq := (sq_lt_sq₀ hs0 (hs0.trans ht.1.le)).mpr ht.1
    linarith only [hs2,hb,hsq]
  · rw [min_eq_right h,max_eq_left h] at ht
    apply Or.inr
    refine ⟨?_,?_⟩
    · change t^2+‖y‖^2≤(1:ℝ)^2
      have hsq := (sq_le_sq₀ (ht0.trans ht.1.le) hs0).mpr ht.2
      linarith only [hs2,hsq]
    · intro hk
      exact not_le_of_gt ht.1 (le_top_of_mem K hc hk)

/-- For an actual compact convex body with an outward apex and inner/outer
ball containment, the physical slice defect between its top and the sphere
top is controlled from below by the normalized profile energy. -/
theorem radial_physical_slice_lower [FiniteDimensional ℝ E]
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    {h T:ℝ} (hh : 0<h) (hh1 : h≤1/2)
    (hsafe : h*T^2<(1-h)^2) (herr : h*(1+2*T^2)≤1/2)
    (hinner : ballSquared (1-h) ⊆ K)
    (houter : K⊆ballSquared (1+h))
    (hapex : (1+h,(0:E))∈K) (θ:E) (he : ‖θ‖=1)
    {t:ℝ} (ht : t∈Icc 0 T) :
    let y := (Real.sqrt h*t) • θ
    let s := Real.sqrt (1-‖y‖^2)
    (radialProfile K h θ t+t^2/2)^2-6*h*(1+2*T^2)^3 ≤
       (∫ r in min s (top K y)..max s (top K y), |‖y‖^2+r^2-1|)/h^2 := by
  dsimp only
  let y := (Real.sqrt h*t) • θ
  let z := radialProfile K h θ t
  have hnorm : ‖y‖^2=h*t^2 := radial_norm_sq h t hh.le θ he
  have htop : top K y=1+h*z := by
    change top K y=1+h*((top K y-1)/h)
    field_simp
    ring
  obtain ⟨_,_,_,hb⟩ := radial_profile_data K hc hcv hh hh1 hsafe hinner houter hapex θ he
  have hz : |z|≤1+2*T^2 := hb t ht
  have hu : t^2≤1+2*T^2 := by
    have hsq := pow_le_pow_left₀ ht.1 ht.2 2
    linarith [sq_nonneg T]
  have hsErr := OutwardVerticalDefect.physical_sphere_slice_error hh herr hu hz
  dsimp only at hsErr
  change (z+t^2/2)^2-6*h*(1+2*T^2)^3 ≤
      (∫ r in min (Real.sqrt (1-‖y‖^2)) (top K y)..
        max (Real.sqrt (1-‖y‖^2)) (top K y), |‖y‖^2+r^2-1|)/h^2
  rw [hnorm,htop]
  have hbound := (abs_le.mp hsErr).1
  linarith

end OutwardTopGraph
#print axioms OutwardTopGraph.vertical_between_zero_top_mem
#print axioms OutwardTopGraph.vertical_segment_in_symmetric_difference
#print axioms OutwardTopGraph.radial_physical_slice_lower
