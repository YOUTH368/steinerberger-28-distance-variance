/- SPDX-License-Identifier: MIT -/
import SharpVolumeNormalizationGeometry
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Pointwise

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Native local-moment normalization for genuine convex bodies: the
explicit recenter-and-rescale affine image is closed convex, bounded,
equal-volume with the unit ball and centered; the squared-moment defect
differs from the raw signed radial-defect integral by a quadratic bound. -/
theorem actual_haar_geometric_normalization_error
    (hd : 2 ≤ Module.finrank ℝ E)
    (K : Set E) (hK : IsClosed K) (hcv : Convex ℝ K) (hb : Bornology.IsBounded K)
    (hVol : (volume : Measure E) K ≠ 0) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let v := (volume : Measure E).real K/V-1
    let a := ∫ x : E, x ∂normalizedVolume K
    let g := V⁻¹*((∫ x : E in K, ‖x‖^2-1)-(∫ x : E in B, ‖x‖^2-1))
    let r := (1+v)^(1/d)
    let L := (fun x : E => a+r • x) ⁻¹' K
    0<r ∧ IsClosed L ∧ Convex ℝ L ∧ Bornology.IsBounded L ∧
      (volume : Measure E) L = (volume : Measure E) B ∧
      (∫ x : E, x ∂normalizedVolume L) = 0 ∧
      (|v| ≤ 1/2 →
        |(∫ x : E, ‖x‖^2 ∂normalizedVolume L)-
          (∫ x : E, ‖x‖^2 ∂normalizedVolume B)-g| ≤
          8*v^2 + 16 * |v| * |g| + 2*‖a‖^2) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let q := 1+2/d
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let v := (volume : Measure E).real K/V-1
  let a := ∫ x : E, x ∂normalizedVolume K
  let g := V⁻¹*((∫ x : E in K, ‖x‖^2-1)-(∫ x : E in B, ‖x‖^2-1))
  let g₀ := V⁻¹*(∫ x : E in K, ‖x‖^2)-q⁻¹-v
  let r := (1+v)^(1/d)
  let f := fun x : E => a+r • x
  let L := f ⁻¹' K
  obtain ⟨hr,_,hLb,hLv,hLc⟩ :=
    actual_haar_equalVolume_centered hd K hK.measurableSet hb hVol
  have hf : Continuous f := continuous_const.add (continuous_const.smul continuous_id)
  have hclosed : IsClosed L := hK.preimage hf
  have hconv : Convex ℝ L := (hcv.translate_preimage_right a).smul_preimage r
  have hg : g₀=g := actual_haar_raw_weighted_defect hd K hK.measurableSet hb
  have hB : (∫ x : E, ‖x‖^2 ∂normalizedVolume B) = q⁻¹ :=
    actual_unitBall_moment hd
  have hh := actual_haar_moment_normalization_error hd K hK.measurableSet hb hVol
  change |v| ≤ 1/2 →
    |(∫ x : E, ‖x‖^2 ∂normalizedVolume L)-q⁻¹-g₀| ≤
      8*v^2 + 16 * |v| * |g₀| + 2*‖a‖^2 at hh
  rw [hg, ← hB] at hh
  exact ⟨hr,hclosed,hconv,hLb,hLv,hLc,hh⟩

#print axioms actual_haar_geometric_normalization_error
end ConvexDistancePolar
