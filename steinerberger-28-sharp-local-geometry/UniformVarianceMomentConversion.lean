/- SPDX-License-Identifier: MIT -/
import SharpAsymptoticMomentSaturation
import NegativeRadialUnitAnnulus
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Finite-scale uniform moment-to-variance estimate, independent of
whether an inward or outward direction attains Hausdorff distance.
This is the exact previously available conversion with a fixed
tolerance gamma; the sufficiently small h cutoff is existential. -/
theorem uniform_unit_variance_moment_conversion
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,∀ K:Set E,unitAdmissible K→unitHausdorff K=h→
      (unitVarianceConversionFactor E-γ)*unitMomentRatio K≤unitVarianceRatio K := by
  let k := unitVarianceConversionFactor E
  let B := closedBall (0:E) 1
  obtain ⟨δ,hδ,hLocal⟩ := actual_convex_variance_local_explicitLeadingFactor hd e₀ he₀ hγ
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
  have hs : ∀ᶠ h:ℝ in 𝓝[>] 0,h<δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hs] with h hh hsmall
  intro K hAdm hH
  have hPos : 0<unitHausdorff K := hH.symm ▸ hh
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus K hAdm hPos
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure K hAdm.1
  have hVL : (volume:Measure E) B=(volume:Measure E) (closure K) := hAdm.2.1.trans hVol.symm
  have hc0 : (∫ x:E,x ∂normalizedVolume (closure K))=0 := by rw [hLaw,hAdm.2.2]
  have hHL : hausdorffDist (closure K) B=h := hH
  have hLoc := hLocal (closure K) isClosed_closure hcv hc.isBounded hVL.symm hc0 (hHL ▸ hsmall)
  let G := (∫ x:E,‖x‖^2 ∂normalizedVolume (closure K))-(∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E))
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  change 0≤G ∧ (k-γ)*G≤VarianceCut.pairDistanceVariance (normalizedVolume (closure K))-
    VarianceCut.pairDistanceVariance (unitBallProb:Measure E) at hLoc
  unfold unitMomentRatio unitVarianceRatio
  rw [hH,←hLaw,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hLoc.2 hP.le

end SharpMomentGeometry
#print axioms SharpMomentGeometry.uniform_unit_variance_moment_conversion
