/- SPDX-License-Identifier: MIT -/
import SharpActualRadialTopGraph
import OutwardTopSliceGeometry
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace OutwardTopGraph
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A graph point of a compact convex body is radially maximal in product
coordinates whenever the body contains a strictly positive axial point. -/
theorem top_ray_no_extension (K : Set (ℝ × F)) (hc:IsCompact K) (hcv:Convex ℝ K)
    (a:ℝ) (ha:0<a) (haK:(a,(0:F))∈K) (y:F) (s:ℝ) (hs:1<s) :
    s • (top K y,y) ∉ K := by
  intro hq
  have hs0 : 0<s := by linarith
  have hi : 0<s⁻¹ := inv_pos.mpr hs0
  have hi1 : s⁻¹<1 := inv_lt_one_of_one_lt₀ hs
  have hmix := hcv hq haK (show 0≤s⁻¹ by positivity)
    (show 0≤1-s⁻¹ by linarith) (by ring : s⁻¹+(1-s⁻¹)=1)
  have hmul : s⁻¹*s=1 := inv_mul_cancel₀ hs0.ne'
  have hEq : s⁻¹ • (s • (top K y,y)) + (1-s⁻¹) • (a,(0:F)) =
      (top K y+(1-s⁻¹)*a,y) := by
    rw [smul_smul,hmul,one_smul]
    ext <;> simp
  rw [hEq] at hmix
  have ht := le_top_of_mem K hc hmix
  have hp : 0<(1-s⁻¹)*a := mul_pos (by linarith) ha
  linarith

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem axis_top_point_no_radial_extension (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K)
    (e:E) (he:‖e‖=1) (a:ℝ) (ha:0<a) (haK:a•e∈K) (h:ℝ) (x:(ℝ∙e)ᗮ)
    (s:ℝ) (hs:1<s) : s•axisTopPoint K e he h x ∉ K := by
  let C := canonicalAxisCoordinates e he
  let Kp := axisProductBody K e he
  have hcP : IsCompact Kp := hc.image C.toLinearMap.continuous_of_finiteDimensional
  have hcvP : Convex ℝ Kp := hcv.linear_image C.toLinearMap
  obtain ⟨_,hCe,_⟩ := canonicalAxisCoordinates_data e he
  have haP : (a,(0:(ℝ∙e)ᗮ))∈Kp := by
    refine ⟨a•e,haK,?_⟩
    change C (a•e)=(a,0)
    rw [map_smul,hCe]
    simp
  intro hq
  have hqP : s•(top Kp (Real.sqrt h•x),Real.sqrt h•x)∈Kp := by
    refine ⟨s•axisTopPoint K e he h x,hq,?_⟩
    change C (s•axisTopPoint K e he h x)=_
    rw [map_smul]
    unfold axisTopPoint
    rw [LinearEquiv.apply_symm_apply]
  exact top_ray_no_extension Kp hcP hcvP a ha haP _ s hs hqP

#print axioms top_ray_no_extension
#print axioms axis_top_point_no_radial_extension
end OutwardTopGraph
