/- SPDX-License-Identifier: MIT -/
import SymmetricAmbientDiskEnergy
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The calibrated cone residual and spherical annular residual both
vanish for every actual centrally symmetric asymptotically optimal
family, about any genuine chosen outward apex direction. The proof
uses the half-moment energy upper bound, not the total doubled mass. -/
theorem symmetric_asymptotic_optimal_axis_and_annulus_L2
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R:ℝ) (hTR:calibratedRadius (Module.finrank ℝ E:ℝ)≤R) :
    Tendsto (fun i=>axisTopResidual (closure (K i)) (e i) (he i) (unitHausdorff (K i))) l (𝓝 0) ∧
    Tendsto (fun i=>axisTopAnnulusEnergy (closure (K i)) (e i) (he i)
      (unitHausdorff (K i)) (calibratedRadius (Module.finrank ℝ E:ℝ)) R) l (𝓝 0) := by
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let H := fun i=>unitHausdorff (K i)
  let D := outwardSharpMomentCoefficient e₀
  let E₀ := diskEnergyError e₀ R
  let P := fun i=>axisTopResidual (closure (K i)) (e i) (he i) (H i)
  let Q := fun i=>axisTopAnnulusEnergy (closure (K i)) (e i) (he i) (H i) T R
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hR : 0<R := hT.trans_le hTR
  have hMom := symmetric_asymptotic_optimal_moment_ratio e₀ he₀ hd K hAdm hSym hPos hH hRatio
  let U := fun i=>unitMomentRatio (K i)/2-D+H i*E₀
  have hUpper : Tendsto U l (𝓝 0) := by
    change Tendsto (fun i=>unitMomentRatio (K i)) l (𝓝 (2*D)) at hMom
    have h := ((hMom.div_const 2).sub_const D).add (hH.mul_const E₀)
    have heq : 2*D/2-D+0*E₀=0 := by ring
    rw [heq] at h
    exact h
  let δ := 1/(16*(1+R^2))
  have hδ : 0<δ := by unfold δ; positivity
  have hSmall := hH.eventually (Iio_mem_nhds hδ)
  have hEst : ∀ᶠ i in l,P i≤U i ∧ Q i≤U i := by
    filter_upwards [hSmall,hAdm,hSym,hPos,hApex] with i hhi ha hSymi hp hap
    let h := H i
    have hh : 0<h := hp
    have hhδ : h<δ := hhi
    have hProd : h*(16*(1+R^2))<1 := (lt_div_iff₀ (by positivity : (0:ℝ)<16*(1+R^2))).1 hhδ
    have hh1 : h≤1/4 := by nlinarith [mul_nonneg hh.le (sq_nonneg R)]
    have hsafe : h*R^2<(1-h)^2 := by
      have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4)
        (show (3:ℝ)/4≤1-h by linarith) 2
      nlinarith only [hProd,hh,hpow]
    have herr : h*(1+2*R^2)≤1/2 := by nlinarith only [hProd,hh]
    have hsafeT : h*T^2<(1-h)^2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hTR 2) hh.le).trans_lt hsafe
    rcases ha with ⟨hcv,hV,hcenter⟩
    let L := closure (K i)
    let B := closedBall (0:E) 1
    obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
    have hVL : (volume:Measure E) B=(volume:Measure E) L := hV.trans hVol.symm
    have hL0 : (volume:Measure E) L≠0 := hVL.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    have hLt : (volume:Measure E) L≠∞ := hVL.symm.trans_ne measure_closedBall_lt_top.ne
    have hbL := convex_isBounded_of_positive_finite_volume L isClosed_closure.measurableSet hcv.closure hL0 hLt
    have hcL : IsCompact L := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbL⟩
    have hneL : L.Nonempty := by
      by_contra hn
      exact hL0 (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
    have hHL : hausdorffDist L B=h := rfl
    have hGeo := compact_convex_hausdorff_annulus_dichotomy L hcL hcv.closure hneL (hHL ▸ hh)
    dsimp only at hGeo
    rw [hHL] at hGeo
    have hSymL := originSymmetric_closure (K i) hSymi
    have hBig := actual_symmetric_axis_disk_energy_upper L hcL hcv.closure hd hSymL hVL (e i) (he i) hh
      (by linarith) hR hsafe herr hGeo.1 hGeo.2.1 hap
    have hInner := actual_axis_calibrated_disk_energy_lower L hcL hcv.closure hd (e i) (he i) hh
      (by linarith) hsafeT hGeo.1 hGeo.2.1 hap
    have hSplit := axis_disk_energy_split L hcL hcv.closure (e i) (he i) hh
      (by linarith) hTR hsafe hGeo.1 hGeo.2.1 hap
    have hError : diskEnergyError (e i) R=E₀ := by
      unfold E₀ diskEnergyError outwardVolumeRatio
      rw [transverse_volume_independent (e i) e₀ (he i) he₀]
    rw [hError,hLaw] at hBig
    change 2*(axisTopDiskEnergy L (e i) (he i) h R-h*E₀)≤unitMomentRatio (K i) at hBig
    rw [outward_coefficient_direction_independent (e i) e₀ (he i) he₀] at hInner
    change D+axisTopResidual L (e i) (he i) h≤axisTopDiskEnergy L (e i) (he i) h T at hInner
    change axisTopAnnulusEnergy L (e i) (he i) h T R=
      axisTopDiskEnergy L (e i) (he i) h R-axisTopDiskEnergy L (e i) (he i) h T at hSplit
    have hAnn : 0≤axisTopAnnulusEnergy L (e i) (he i) h T R := by
      unfold axisTopAnnulusEnergy
      apply div_nonneg
      · apply integral_nonneg
        intro x
        exact sq_nonneg _
      · exact measureReal_nonneg
    have hRes := axisTopResidual_nonneg L (e i) (he i) h
    change axisTopResidual L (e i) (he i) h≤unitMomentRatio (K i)/2-D+h*E₀ ∧
      axisTopAnnulusEnergy L (e i) (he i) h T R≤unitMomentRatio (K i)/2-D+h*E₀
    constructor <;> linarith
  have hNonneg : ∀ᶠ i in l,0≤Q i := by
    filter_upwards [] with i
    unfold Q axisTopAnnulusEnergy
    apply div_nonneg
    · apply integral_nonneg
      intro x
      exact sq_nonneg _
    · exact measureReal_nonneg
  have hPnon : ∀ᶠ i in l,0≤P i := Eventually.of_forall (fun i=>axisTopResidual_nonneg _ _ _ _)
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper hPnon (hEst.mono fun _ hi=>hi.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper hNonneg (hEst.mono fun _ hi=>hi.2)⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_axis_and_annulus_L2
