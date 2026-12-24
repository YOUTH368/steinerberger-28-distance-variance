/- SPDX-License-Identifier: MIT -/
import SharpVolumeNormalizationScalar
import SharpVolumeNormalizationHaar
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform absolute error bound coupling the actual affine-normalized Haar
second moment to its raw radial defect, with explicit quadratic cancellation. -/
theorem actual_haar_moment_normalization_error
    (hd : 2 ≤ Module.finrank ℝ E)
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (hVol : (volume : Measure E) K ≠ 0) :
    let d : ℝ := Module.finrank ℝ E
    let q := 1+2/d
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let v := (volume : Measure E).real K / V-1
    let a := ∫ x : E, x ∂normalizedVolume K
    let g := V⁻¹*(∫ x : E in K, ‖x‖^2) - q⁻¹-v
    let r := (1+v)^(1/d)
    let L := (fun x : E => a+r • x) ⁻¹' K
    |v| ≤ 1/2 →
    |(∫ x : E, ‖x‖^2 ∂normalizedVolume L)-q⁻¹-g| ≤
      8*v^2 + 16 * |v| * |g| + 2*‖a‖^2 := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let q := 1+2/d
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let v := (volume : Measure E).real K / V-1
  let a := ∫ x : E, x ∂normalizedVolume K
  let g := V⁻¹*(∫ x : E in K, ‖x‖^2)-q⁻¹-v
  let r := (1+v)^(1/d)
  let L := (fun x : E => a+r • x) ⁻¹' K
  change |v| ≤ 1/2 →
    |(∫ x : E, ‖x‖^2 ∂normalizedVolume L)-q⁻¹-g| ≤
      8*v^2 + 16 * |v| * |g| + 2*‖a‖^2
  intro hv
  have hd' : 2≤d := by
    change 2≤(Module.finrank ℝ E:ℝ)
    exact_mod_cast hd
  have hq₀ : 1≤q := by
    unfold q
    linarith [div_nonneg (by norm_num : (0:ℝ)≤2) (by linarith : 0≤d)]
  have hq₁ : q≤2 := by
    unfold q
    linarith [(div_le_one (by linarith : 0<d)).mpr hd']
  have h := actual_haar_moment_normalization hd K hK hb hVol
  change (∫ x : E, ‖x‖^2 ∂normalizedVolume L)-q⁻¹ =
    (1+v)^(-q)*(q⁻¹+v+g) - (1+v)^(1-q)*‖a‖^2-q⁻¹ at h
  rw [h]
  exact SharpVolumeNormalization.normalizedMoment_error hq₀ hq₁ hv

#print axioms actual_haar_moment_normalization_error
end ConvexDistancePolar
