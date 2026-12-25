/- SPDX-License-Identifier: MIT -/
import CalibratedNegativeRadiusContinuity
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A family of sets in varying transverse spaces that eventually lies
between the tightened and relaxed calibrated annuli for every sufficiently
small level margin converges in Hausdorff distance to the calibrated annulus.
This abstract transfer also applies to actual angular projection sets. -/
theorem negative_annuli_tendsto_of_eventually_sandwich
    {ι:Type*} {l:Filter ι} (e:ι→E)
    (S:∀ i,Set ((ℝ∙e i)ᗮ))
    {T τ:ℝ} (hT:0<T) (hT2:2<T^2)
    (hτ:0<τ) (hτD:τ<calibratedNegativeDepth T)
    (hSand:∀ η:ℝ, 0<η → 0<τ-η → τ+η<calibratedNegativeDepth T →
      ∀ᶠ i in l,
        radialAnnulus (calibratedNegativeInnerRadius T (τ+η)) (calibratedNegativeOuterRadius T (τ+η))⊆S i ∧
        S i⊆radialAnnulus (calibratedNegativeInnerRadius T (τ-η)) (calibratedNegativeOuterRadius T (τ-η))) :
    Tendsto (fun i=>hausdorffDist (S i)
        (radialAnnulus (calibratedNegativeInnerRadius T τ) (calibratedNegativeOuterRadius T τ))) l (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨η,hη,hηlo,hηhi,hOuterLeft,hOuterRight,hInnerLeft,hInnerRight⟩ :=
    calibrated_negative_radii_nearby hτ hτD (show 0<ε/2 by positivity)
  have htarget := calibrated_negative_radial_level_radius_spec hT hT2 hτ hτD
  have hinn := calibrated_negative_radial_level_radius_spec hT hT2
    (show 0<τ+η by linarith) hηhi
  have hout := calibrated_negative_radial_level_radius_spec hT hT2 hηlo
    (show τ-η<calibratedNegativeDepth T by linarith only [hτD,hη])
  filter_upwards [hSand η hη hηlo hηhi] with i hs
  have hbd := radial_annulus_hausdorff_le_of_sandwich (S i)
      htarget.1 htarget.2.1.le hinn.1.le hinn.2.1.le hout.1
      (show 0≤ε/2 by positivity) hOuterLeft.le hOuterRight.le hInnerLeft.le hInnerRight.le hs.1 hs.2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  exact hbd.trans_lt (by linarith)

end OutwardTopGraph
#print axioms OutwardTopGraph.negative_annuli_tendsto_of_eventually_sandwich
