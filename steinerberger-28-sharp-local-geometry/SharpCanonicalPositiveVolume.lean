/- SPDX-License-Identifier: MIT -/
import SharpVarianceAllScaleOptimal
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Explicit radius of the actual equal-volume ball. -/
def canonicalEqualVolumeRadius (K:Set E) : ℝ :=
  ((volume:Measure E).real K/(volume:Measure E).real (closedBall (0:E) 1))^
    ((Module.finrank ℝ E:ℝ)⁻¹)

theorem canonical_equal_volume_radius_data (K:Set E)
    (hK0:(volume:Measure E) K≠0) (hKfin:(volume:Measure E) K≠∞)
    (a:E) (hd:0<Module.finrank ℝ E) :
    0<canonicalEqualVolumeRadius K ∧
      (volume:Measure E) (closedBall a (canonicalEqualVolumeRadius K))=(volume:Measure E) K := by
  let d := Module.finrank ℝ E
  let C := closedBall (0:E) 1
  let V := (volume:Measure E).real K
  let W := (volume:Measure E).real C
  let r := canonicalEqualVolumeRadius K
  have hV : 0<V := ENNReal.toReal_pos hK0 hKfin
  have hW : 0<W := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hr : 0<r := Real.rpow_pos_of_pos (div_pos hV hW) _
  have hrpow : r^d=V/W := Real.rpow_inv_natCast_pow (div_nonneg hV.le hW.le) hd.ne'
  have hVolR : (volume:Measure E).real (closedBall a r)=V := by
    rw [Measure.addHaar_real_closedBall' volume a hr.le,hrpow]
    change V/W*W=V
    field_simp
  refine ⟨hr,?_⟩
  exact (ENNReal.toReal_eq_toReal_iff' measure_closedBall_lt_top.ne hKfin).mp hVolR

/-- Uniform sharp bound on every arbitrary positive finite-volume convex
set, using its canonical actual equal-volume radius and actual centroid.
No closedness, boundedness, measurability or preselected radius hypothesis. -/
theorem canonical_positive_volume_sharp_variance_lower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, Convex ℝ K →
      (volume:Measure E) K≠0 → (volume:Measure E) K≠∞ →
      let a := ∫ x:E,x ∂normalizedVolume K
      let r := canonicalEqualVolumeRadius K
      0<r ∧ scaleAdmissible K a r ∧
      (scaleHausdorff K a r=h → sharpUnitCoefficient e-ε≤scaleVarianceRatio K a r) := by
  filter_upwards [all_scale_convex_sharp_variance_lower_uniform e he hd hε] with h hh
  intro K hcv hK0 hKfin
  dsimp only
  let a := ∫ x:E,x ∂normalizedVolume K
  let r := canonicalEqualVolumeRadius K
  obtain ⟨hr,hV⟩ := canonical_equal_volume_radius_data K hK0 hKfin a (by omega)
  refine ⟨hr,⟨hcv,hV,rfl⟩,?_⟩
  intro hH
  have H := hh K hcv r hr hV hH
  unfold scaleVarianceRatio
  rw [hH]
  exact H

/-- The explicit sharp coefficient is independent of the unit axis
chosen for the construction. This follows from the exact genuine
variational-envelope limit rather than any unproved rotation formula. -/
theorem sharp_unit_coefficient_axis_independent
    (e f:E) (he:‖e‖=1) (hf:‖f‖=1) (hd:2≤Module.finrank ℝ E) :
    sharpUnitCoefficient e=sharpUnitCoefficient f := by
  exact tendsto_nhds_unique (local_unit_variance_envelope_exact e he hd)
    (local_unit_variance_envelope_exact f hf hd)

theorem sharp_unit_coefficient_positive (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) : 0<sharpUnitCoefficient e := by
  let d : ℝ := Module.finrank ℝ E
  let M := VarianceCut.innerSpaceMean (unitBallProb:Measure E) unitBallProb
  let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
  obtain ⟨_,_,hk⟩ := actual_variance_conversion_factor_exact_positive hd e he
  change 0<k at hk
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hW : 0<(volume:Measure E).real (closedBall (0:E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hV : 0<(volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hR : 0<calibratedRadius d := by unfold calibratedRadius; positivity
  have hD : 0<outwardSharpMomentCoefficient e := by
    unfold outwardSharpMomentCoefficient outwardVolumeRatio
    change 0<((volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1)/(volume:Measure E).real (closedBall (0:E) 1))*
      (8*(calibratedRadius d)^(Module.finrank ℝ E-1)/(d^2*(d+1)*(d+3)))
    positivity
  exact mul_pos hk hD

end SharpMomentGeometry
#print axioms SharpMomentGeometry.canonical_equal_volume_radius_data
#print axioms SharpMomentGeometry.canonical_positive_volume_sharp_variance_lower
#print axioms SharpMomentGeometry.sharp_unit_coefficient_axis_independent
#print axioms SharpMomentGeometry.sharp_unit_coefficient_positive
