/- SPDX-License-Identifier: MIT -/
import TotalNegativeRayCone
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- All true inward missing directions lie on the selected side
eventually in the unrestricted sharp class. The whole unit-ball
directional sector has the same normalized sharp volume law. -/
theorem asymptotic_optimal_total_solid_angle_volume_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let d := Module.finrank ℝ E
    let T := calibratedRadius (d:ℝ)
    Tendsto (fun i=>normalizedTotalNegativeRayConeVolume (closure (K i)) (e i)
      (unitHausdorff (K i)) τ) l
      (𝓝 ((calibratedNegativeOuterRadius T τ^(d-1)-
        calibratedNegativeInnerRadius T τ^(d-1))/(d:ℝ))) := by
  dsimp only
  have hd' : (2:ℝ)≤Module.finrank ℝ E := by exact_mod_cast hd
  have hD : 1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))≤1 := by
    apply (div_le_one (by positivity)).2
    nlinarith
  have hτ1 : τ≤1 := hτD.le.trans hD
  have hLoc := asymptotic_optimal_negative_radial_axis_bound e₀ he₀ hd K hAdm hPos hH hRatio e he hApex τ hτ hτ1
  have hSQ : Tendsto (fun i=>Real.sqrt (unitHausdorff (K i))) l (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
  have hSR : Tendsto (fun i=>10*Real.sqrt (unitHausdorff (K i))) l (𝓝 0) := by
    simpa [mul_comm] using hSQ.mul_const (10:ℝ)
  have hSmall := hSR.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hEq : ∀ᶠ i in l,
      normalizedNegativeRayConeVolume (closure (K i)) (e i) (unitHausdorff (K i)) τ =
      normalizedTotalNegativeRayConeVolume (closure (K i)) (e i) (unitHausdorff (K i)) τ := by
    filter_upwards [hLoc,hSmall] with i hl hs
    have hOr : ∀ f:E,‖f‖=1→(1-τ*unitHausdorff (K i))•f∉closure (K i)→0≤⟪f,e i⟫_ℝ := by
      intro f hf hm
      exact (positive_inner_of_short_unit_chord (he i) hf ((hl f hf hm).trans_lt hs)).le
    unfold normalizedNegativeRayConeVolume normalizedTotalNegativeRayConeVolume
    rw [totalNegativeRayCone_eq_oriented (closure (K i)) (e i) (unitHausdorff (K i)) τ hOr]
  exact (asymptotic_optimal_actual_solid_angle_volume_limit e₀ he₀ hd K hAdm hPos hH hRatio e he hApex hτ hτD).congr' hEq

/-- In the symmetric sharp class the full missing-direction sector has
two antipodal congruent, disjoint parts. The exact leading constant
in the normalized whole-cone volume is twice the one-sector constant. -/
theorem symmetric_asymptotic_optimal_total_solid_angle_volume_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let d := Module.finrank ℝ E
    let T := calibratedRadius (d:ℝ)
    Tendsto (fun i=>normalizedTotalNegativeRayConeVolume (closure (K i)) (e i)
      (unitHausdorff (K i)) τ) l
      (𝓝 (2*((calibratedNegativeOuterRadius T τ^(d-1)-
        calibratedNegativeInnerRadius T τ^(d-1))/(d:ℝ)))) := by
  dsimp only
  have hd' : (2:ℝ)≤Module.finrank ℝ E := by exact_mod_cast hd
  have hD : 1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))≤1 := by
    apply (div_le_one (by positivity)).2
    nlinarith
  have hτ1 : τ≤1 := hτD.le.trans hD
  have hLoc := symmetric_asymptotic_optimal_negative_radial_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex τ hτ hτ1
  have hSQ : Tendsto (fun i=>Real.sqrt (unitHausdorff (K i))) l (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
  have hSR : Tendsto (fun i=>10*Real.sqrt (unitHausdorff (K i))) l (𝓝 0) := by
    simpa [mul_comm] using hSQ.mul_const (10:ℝ)
  have hSmall := hSR.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hEq : ∀ᶠ i in l,
      2*normalizedNegativeRayConeVolume (closure (K i)) (e i) (unitHausdorff (K i)) τ =
      normalizedTotalNegativeRayConeVolume (closure (K i)) (e i) (unitHausdorff (K i)) τ := by
    filter_upwards [hLoc,hSmall,hSym] with i hl hs hsy
    have hNoEq : ∀ f:E,‖f‖=1→(1-τ*unitHausdorff (K i))•f∉closure (K i)→⟪f,e i⟫_ℝ≠0 := by
      intro f hf hm heq
      have hloc := hl f hf hm
      rw [projective_chord_eq_oriented (e i) f (he i) hf heq.ge] at hloc
      have hPos' := positive_inner_of_short_unit_chord (he i) hf (hloc.trans_lt hs)
      linarith only [heq,hPos']
    have hVol := totalNegativeRayCone_real_volume_eq_twice (closure (K i)) isClosed_closure
      (originSymmetric_closure (K i) hsy) (e i) (unitHausdorff (K i)) τ hNoEq
    unfold normalizedNegativeRayConeVolume normalizedTotalNegativeRayConeVolume
    rw [hVol]
    ring
  have hL := (symmetric_asymptotic_optimal_actual_solid_angle_volume_limit
    e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex hτ hτD).const_mul (2:ℝ)
  exact hL.congr' hEq

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_total_solid_angle_volume_limit
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_total_solid_angle_volume_limit
