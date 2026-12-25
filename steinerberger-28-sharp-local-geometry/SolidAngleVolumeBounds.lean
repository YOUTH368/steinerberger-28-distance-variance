/- SPDX-License-Identifier: MIT -/
import SlopeConeOuterContainment
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Haar-preserving product coordinates transport the exact truncated
annular cone volume to ambient space. -/
theorem volume_axis_slopeAnnulus (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E)
    {L a b:ℝ} (hL:0≤L) (ha:0≤a) (hab:a≤b) :
    let m := Module.finrank ℝ ((ℝ∙e)ᗮ)
    (volume:Measure E) ((canonicalAxisCoordinates e he) ⁻¹' slopeAnnulus L a b) =
      ENNReal.ofReal ((L^(m+1)/(m+1))*(b^m-a^m)*
        (volume:Measure ((ℝ∙e)ᗮ)).real (closedBall 0 1)) := by
  dsimp only
  have he0 : e≠0 := by intro h; rw [h,norm_zero] at he; norm_num at he
  have hLdim : Module.finrank ℝ (ℝ∙e)=1 := finrank_span_singleton he0
  have hp : 0<Module.finrank ℝ ((ℝ∙e)ᗮ) := by
    have H := (ℝ∙e).finrank_add_finrank_orthogonal
    omega
  let _ : Nontrivial ((ℝ∙e)ᗮ) := Module.nontrivial_of_finrank_pos hp
  obtain ⟨hF,_,_⟩ := canonicalAxisCoordinates_data e he
  rw [hF.measure_preimage (measurableSet_slopeAnnulus (F:=((ℝ∙e)ᗮ)) L a b).nullMeasurableSet]
  exact slopeAnnulus_volume hL ha hab

/-- Genuine solid-angle volume bounds obtained without any spherical
Jacobian or unsupported sphere surface measure identity. -/
theorem actualNegativeRayCone_volume_sandwich (C:Set E) (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E)
    {h τ ai bi ao bo:ℝ} (hh:0<h)
    (hai:0≤ai) (habi:ai≤bi) (hbi:h*bi^2<1)
    (hao:0≤ao) (habo:ao≤bo) (hbo:h*bo^2<1)
    (hin:radialAnnulus ai bi⊆projectedNegativeRadialSet C e he h τ)
    (hout:projectedNegativeRadialSet C e he h τ⊆radialAnnulus ao bo) :
    let m := Module.finrank ℝ ((ℝ∙e)ᗮ)
    let w := (volume:Measure ((ℝ∙e)ᗮ)).real (closedBall 0 1)
    let L := Real.sqrt (1-h*bi^2)
    ENNReal.ofReal ((L^(m+1)/(m+1))*(raySlopeRadius h bi^m-raySlopeRadius h ai^m)*w)≤
      (volume:Measure E) (actualNegativeRayCone C e h τ) ∧
    (volume:Measure E) (actualNegativeRayCone C e h τ)≤
      ENNReal.ofReal ((1/(m+1))*(raySlopeRadius h bo^m-raySlopeRadius h ao^m)*w) := by
  dsimp only
  constructor
  · have hhV := volume_axis_slopeAnnulus e he hd
      (Real.sqrt_nonneg (1-h*bi^2)) (raySlopeRadius_nonneg hai) (raySlopeRadius_mono hh hai habi hbi)
    rw [←hhV]
    exact measure_mono (slopeCone_inner_subset_actual C e he hh hai habi hbi hin)
  · have hhV := volume_axis_slopeAnnulus e he hd
      (show 0≤(1:ℝ) by norm_num) (raySlopeRadius_nonneg hao) (raySlopeRadius_mono hh hao habo hbo)
    simp only [one_pow] at hhV
    rw [←hhV]
    exact measure_mono (slopeCone_actual_subset_outer C e he hh hao habo hbo hout)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.volume_axis_slopeAnnulus
#print axioms SharpMomentGeometry.actualNegativeRayCone_volume_sandwich
