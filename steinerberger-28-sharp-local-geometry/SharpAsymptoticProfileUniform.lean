/- SPDX-License-Identifier: MIT -/
import SharpAsymptoticProfileRigidity
import OutwardAmbientUniformResidual
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Sharp asymptotic profile rigidity upgraded from Haar L² to uniform
convergence on the ENTIRE calibrated normalized transverse closed disk,
including its boundary. The actual outward apex directions may vary
arbitrarily, and the original bodies need not be closed. -/
theorem asymptotic_optimal_outward_axis_uniform
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    ∀ ε:ℝ,0<ε → ∀ᶠ i in l,
      ∀ x:(ℝ∙e i)ᗮ, x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ)) →
      |axisTopDeviation (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x|<ε := by
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let m := Module.finrank ℝ E-1
  let A := profileLipschitzBound m T
  let W := outwardVolumeRatio e₀
  let H := fun i=>unitHausdorff (K i)
  let R := fun i=>axisTopResidual (closure (K i)) (e i) (he i) (H i)
  have hR := asymptotic_optimal_outward_axis_L2 e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  change Tendsto R l (𝓝 0) at hR
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hm : 0<m := by dsimp [m]; omega
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hA : 0<A := profileLipschitzBound_pos m hm hT
  have hW : 0<W := by
    unfold W outwardVolumeRatio
    have h₁ : 0<(volume:Measure (ℝ∙e₀)ᗮ).real (closedBall 0 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
    have h₂ : 0<(volume:Measure E).real (closedBall (0:E) 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
    exact div_pos h₁ h₂
  intro ε hε
  let ρ := min (T/2) (ε/(4*(A+1)))
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hρT : ρ≤T := (min_le_left _ _).trans (by linarith)
  have hρbound : ρ≤ε/(4*(A+1)) := min_le_right _ _
  have hsmall : 2*ρ*A≤ε/2 := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<4*(A+1))).1 hρbound
    nlinarith only [hh,hρ.le]
  let c := (ε/2)^2*ρ^m*W
  have hc : 0<c := by unfold c; positivity
  have hRsmall := hR.eventually (Iio_mem_nhds hc)
  have hHsmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  filter_upwards [hRsmall,hHsmall,hPos,hAdm,hApex] with i hRi hHi hpi hAi hap
  intro x hx
  by_contra! hn
  rcases hAi with ⟨hcv,hV,hcenter⟩
  let L := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVL : (volume:Measure E) B=(volume:Measure E) L := hV.trans hVol.symm
  have hL0 : (volume:Measure E) L≠0 := hVL.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hLt : (volume:Measure E) L≠∞ := hVL.symm.trans_ne measure_closedBall_lt_top.ne
  have hbL := convex_isBounded_of_positive_finite_volume L isClosed_closure.measurableSet hcv.closure hL0 hLt
  have hcL : IsCompact L := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbL⟩
  have hneL : L.Nonempty := by
    by_contra hnn
    exact hL0 (by rw [Set.not_nonempty_iff_eq_empty.mp hnn,measure_empty])
  have hHL : hausdorffDist L B=H i := rfl
  have hGeo := compact_convex_hausdorff_annulus_dichotomy L hcL hcv.closure hneL (hHL ▸ hpi)
  dsimp only at hGeo
  rw [hHL] at hGeo
  have hLow := axisTopResidual_lower_of_large L hcL hcv.closure hd (e i) (he i) hpi hHi.le
    hGeo.1 hGeo.2.1 hap hε hρ hρT hsmall x hx hn
  have hVolEq : outwardVolumeRatio (e i)=W := by
    unfold outwardVolumeRatio W
    rw [transverse_volume_independent (e i) e₀ (he i) he₀]
    rfl
  rw [hVolEq] at hLow
  change c≤R i at hLow
  exact (not_le_of_gt hRi) hLow

/-- Full geometric uniform-profile rigidity for every actual asymptotically
optimal family, with a choice of true attaining outward axes constructed
from the actual body. This is not a claim of uniqueness of the whole body
away from the shrinking calibrated cap. -/
theorem asymptotic_optimal_profile_uniform_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) ∧
      ∀ ε:ℝ,0<ε → ∀ᶠ i in l,
        ∀ x:(ℝ∙e i)ᗮ, x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ)) →
        |axisTopDeviation (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x|<ε := by
  obtain ⟨e,he,hApex,_⟩ := asymptotic_optimal_profile_rigidity e₀ he₀ hd K hAdm hPos hH hRatio
  exact ⟨e,he,hApex,asymptotic_optimal_outward_axis_uniform e₀ he₀ hd K hAdm hPos hH hRatio e he hApex⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_outward_axis_uniform
#print axioms SharpMomentGeometry.asymptotic_optimal_profile_uniform_rigidity
