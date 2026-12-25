/- SPDX-License-Identifier: MIT -/
import PositiveProjectedExactSandwichActual
import PositiveDiskHaarSqueeze
import PositiveRadialLevelAxisBound
import SymmetricActualRadialTopGraph
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem asymptotic_optimal_projected_positive_haar_volume_and_symmDiff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ) (hτ1:τ<1) :
    let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
    let a:=calibratedRadialLevelRadius T τ
    let m:=Module.finrank ℝ E-1
    let S:=fun i=>projectedPositiveRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i)/
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 (a^m)) ∧
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i ∆ closedBall 0 a)/
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0) := by
  apply normalized_positive_disk_volume_and_symmDiff_tendsto e he hd _ hH _ hτ hτ1
  intro η hη hlo hhi
  exact asymptotic_optimal_projected_positive_exact_disk_sandwich e₀ he₀ hd K hAdm hPos hH hRatio e he hApex hτ hη hlo hhi

#print axioms asymptotic_optimal_projected_positive_haar_volume_and_symmDiff
theorem symmetric_asymptotic_optimal_projected_positive_haar_volume_and_symmDiff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ) (hτ1:τ<1) :
    let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
    let a:=calibratedRadialLevelRadius T τ
    let m:=Module.finrank ℝ E-1
    let S:=fun i=>projectedPositiveRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i)/
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 (a^m)) ∧
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i ∆ closedBall 0 a)/
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0) := by
  apply normalized_positive_disk_volume_and_symmDiff_tendsto e he hd _ hH _ hτ hτ1
  intro η hη hlo hhi
  exact symmetric_asymptotic_optimal_projected_positive_exact_disk_sandwich e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex hτ hη hlo hhi

#print axioms symmetric_asymptotic_optimal_projected_positive_haar_volume_and_symmDiff
end SharpMomentGeometry
