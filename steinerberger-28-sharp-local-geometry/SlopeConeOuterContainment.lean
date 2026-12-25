/- SPDX-License-Identifier: MIT -/
import SlopeConeInnerContainment
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If the actual missing-ray projection is contained in a closed annulus
strictly inside the disk, the whole unit-ball sector lies in the outer
annular cone truncated at unit axial coordinate. -/
theorem slopeCone_actual_subset_outer
    (C:Set E) (e:E) (he:‖e‖=1) {h τ a b:ℝ}
    (hh:0<h) (ha:0≤a) (hab:a≤b) (hb:h*b^2<1)
    (hout:projectedNegativeRadialSet C e he h τ⊆radialAnnulus a b) :
    actualNegativeRayCone C e h τ ⊆
      (canonicalAxisCoordinates e he) ⁻¹'
      slopeAnnulus 1 (raySlopeRadius h a) (raySlopeRadius h b) := by
  let F := canonicalAxisCoordinates e he
  let A := raySlopeRadius h a
  let B := raySlopeRadius h b
  intro x hx
  let f := rayDirection x
  let y := projectedRayProjection e he h f
  change x∈closedBall (0:E) 1 ∧ x≠0 ∧ 0≤⟪f,e⟫_ℝ ∧ (1-τ*h)•f∉C at hx
  obtain ⟨hxBall,hx0,hdot,hm⟩ := hx
  have hf : ‖f‖=1 := rayDirection_norm_eq_one hx0
  have hy : y∈projectedNegativeRadialSet C e he h τ :=
    (projectedNegativeRadialSet_ray_iff C e he hh f hf hdot).2 hm
  have hAnn := hout hy
  change a≤‖y‖ ∧ ‖y‖≤b at hAnn
  have hInside : h*‖y‖^2<1 := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (ha.trans hab)).2 hAnn.2
    exact (mul_le_mul_of_nonneg_left hsq hh.le).trans_lt hb
  have hz : 0<(F x).1 := slopeRay_positive_axis_of_projection e he hh x hx0 hdot hInside
  have hrel := slopeRay_coordinate_relation e he hh x hx0 hz
  change ‖f‖=1 ∧ 0<⟪f,e⟫_ℝ ∧ h*‖y‖^2<1 ∧
    ‖(F x).2‖=(F x).1*raySlopeRadius h ‖y‖ at hrel
  have hA := raySlopeRadius_mono hh ha hAnn.1 hInside
  have hB := raySlopeRadius_mono hh (norm_nonneg y) hAnn.2 hb
  obtain ⟨_,_,hNorm⟩ := canonicalAxisCoordinates_data e he
  have hn := hNorm x
  change (F x).1^2+‖(F x).2‖^2=‖x‖^2 at hn
  have hxle : ‖x‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hxBall
  have hxsq := (sq_le_sq₀ (norm_nonneg x) (by norm_num : 0≤(1:ℝ))).2 hxle
  have hzle : (F x).1≤1 := by
    apply (sq_le_sq₀ hz.le (by norm_num : 0≤(1:ℝ))).1
    nlinarith only [hn,hxsq,sq_nonneg ‖(F x).2‖]
  change (F x).1∈Ioc 0 1 ∧ (F x).1*A≤‖(F x).2‖ ∧
    ‖(F x).2‖≤(F x).1*B
  rw [hrel.2.2.2]
  exact ⟨⟨hz,hzle⟩,mul_le_mul_of_nonneg_left hA hz.le,mul_le_mul_of_nonneg_left hB hz.le⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.slopeCone_actual_subset_outer
