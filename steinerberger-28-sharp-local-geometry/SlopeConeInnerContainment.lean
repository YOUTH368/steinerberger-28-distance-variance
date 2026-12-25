/- SPDX-License-Identifier: MIT -/
import ActualNegativeRayCone
import SlopeAnnulusVolume
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The truncated cone corresponding to any annulus included in the true
missing-ray projection lies inside the actual unit-ball directional
sector. The axial cutoff is exact and ensures the endpoint is inside the
unit ball. -/
theorem slopeCone_inner_subset_actual
    (C:Set E) (e:E) (he:‖e‖=1) {h τ a b:ℝ}
    (hh:0<h) (ha:0≤a) (hab:a≤b) (hb:h*b^2<1)
    (hin:radialAnnulus a b⊆projectedNegativeRadialSet C e he h τ) :
    (canonicalAxisCoordinates e he) ⁻¹'
      slopeAnnulus (Real.sqrt (1-h*b^2)) (raySlopeRadius h a) (raySlopeRadius h b)
        ⊆ actualNegativeRayCone C e h τ := by
  let F := canonicalAxisCoordinates e he
  let L := Real.sqrt (1-h*b^2)
  let A := raySlopeRadius h a
  let B := raySlopeRadius h b
  intro x hx
  change (F x).1∈Ioc 0 L ∧ (F x).1*A≤‖(F x).2‖ ∧
    ‖(F x).2‖≤(F x).1*B at hx
  have hz : 0<(F x).1 := hx.1.1
  have hx0 : x≠0 := by
    intro h
    rw [h,map_zero] at hz
    exact (lt_irrefl (0:ℝ)) hz
  let f := rayDirection x
  let y := projectedRayProjection e he h f
  have hrel := slopeRay_coordinate_relation e he hh x hx0 hz
  change ‖f‖=1 ∧ 0<⟪f,e⟫_ℝ ∧ h*‖y‖^2<1 ∧
    ‖(F x).2‖=(F x).1*raySlopeRadius h ‖y‖ at hrel
  have hD : a≤‖y‖ ∧ ‖y‖≤b := by
    constructor
    · by_contra! hg
      have hha : h*a^2<1 := by
        have hpow := (sq_le_sq₀ ha (ha.trans hab)).2 hab
        exact (mul_le_mul_of_nonneg_left hpow hh.le).trans_lt hb
      have hbad := raySlopeRadius_strictMono hh (norm_nonneg y) hg hha
      have hbad' := mul_lt_mul_of_pos_left hbad hz
      rw [←hrel.2.2.2] at hbad'
      exact (not_lt_of_ge hx.2.1) hbad'
    · by_contra! hg
      have hbad := raySlopeRadius_strictMono hh (ha.trans hab) hg hrel.2.2.1
      have hbad' := mul_lt_mul_of_pos_left hbad hz
      rw [←hrel.2.2.2] at hbad'
      exact (not_lt_of_ge hx.2.2) hbad'
  have hB0 : 0≤B := raySlopeRadius_nonneg (ha.trans hab)
  have hWsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hz.le hB0)).2 hx.2.2
  have hzsq := (sq_le_sq₀ hz.le (Real.sqrt_nonneg _)).2 hx.1.2
  obtain ⟨_,_,hNorm⟩ := canonicalAxisCoordinates_data e he
  have hn := hNorm x
  change (F x).1^2+‖(F x).2‖^2=‖x‖^2 at hn
  have hcut : L^2*(1+B^2)=1 := raySlopeRadius_axial_cutoff hh hb
  have hN : ‖x‖^2≤1 := by
    calc
      ‖x‖^2 = (F x).1^2+‖(F x).2‖^2 := hn.symm
      _ ≤ (F x).1^2*(1+B^2) := by nlinarith only [hWsq]
      _ ≤ L^2*(1+B^2) := mul_le_mul_of_nonneg_right hzsq (by positivity)
      _ = 1 := hcut
  have hxBall : x∈closedBall (0:E) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg x) (by norm_num : 0≤(1:ℝ))).1 (by simpa using hN)
  refine ⟨hxBall,hx0,hrel.2.1.le,?_⟩
  exact (projectedNegativeRadialSet_ray_iff C e he hh f hrel.1 hrel.2.1.le).1 (hin hD)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.slopeCone_inner_subset_actual
