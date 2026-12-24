/- SPDX-License-Identifier: MIT -/
import SharpAsymptoticMomentSaturation
import SymmetricSharpMomentLower
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every asymptotically optimal symmetric variance family also saturates the
doubled genuine radial moment lower coefficient; no assumption on moment
convergence or mismatch mass is needed. -/
theorem symmetric_asymptotic_optimal_moment_ratio
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀))) :
    Tendsto (fun i=>unitMomentRatio (K i)) l (𝓝 (2*outwardSharpMomentCoefficient e₀)) := by
  let k := unitVarianceConversionFactor E
  let D := 2*outwardSharpMomentCoefficient e₀
  let C := 2*sharpUnitCoefficient e₀
  let H := fun i=>unitHausdorff (K i)
  have hk : 0<k := unitVarianceConversionFactor_pos e₀ he₀ hd
  have hC : C=k*D := by change 2*(k*outwardSharpMomentCoefficient e₀)=k*(2*outwardSharpMomentCoefficient e₀); ring
  have hD : 0<D := by
    have hP := sharp_unit_coefficient_positive e₀ he₀ hd
    have hD₀ : 0<outwardSharpMomentCoefficient e₀ := by
      change 0<k*outwardSharpMomentCoefficient e₀ at hP
      exact pos_of_mul_pos_right hP hk.le
    unfold D
    positivity
  have hH' : Tendsto H l (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hH,hPos⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  let γ := k*ε/(4*(D+ε+1))
  have hγ : 0<γ := by unfold γ; positivity
  have hγk : γ≤k := by
    unfold γ
    apply (div_le_iff₀ (by positivity : (0:ℝ)<4*(D+ε+1))).2
    nlinarith [mul_nonneg hk.le hD.le,mul_nonneg hk.le hε.le]
  have hγbound : γ*(D+ε)≤k*ε/4 := by
    have hh : γ*(4*(D+ε+1))=k*ε := by unfold γ; field_simp
    nlinarith only [hh,hγ.le]
  obtain ⟨δ,hδ,hLocal⟩ := actual_convex_variance_local_explicitLeadingFactor hd e₀ he₀ hγ
  have hHsmall := hH.eventually (Iio_mem_nhds hδ)
  have hClose := hRatio.eventually (Iio_mem_nhds (show C<C+k*ε/4 by
    have hh : 0<k*ε/4 := by positivity
    linarith))
  have hLower := symmetric_convex_sharp_moment_lower_uniform e₀ he₀ hd (show 0<ε/2 by positivity)
  filter_upwards [hH'.eventually hLower,hAdm,hSym,hPos,hHsmall,hClose] with i hlo ha hSymi hp hsmall hv
  rcases ha with ⟨hcv,hV,hcenter⟩
  let L := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVL : (volume:Measure E) B=(volume:Measure E) L := hV.trans hVol.symm
  have hL0 : (volume:Measure E) L≠0 := hVL.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hLt : (volume:Measure E) L≠∞ := hVL.symm.trans_ne measure_closedBall_lt_top.ne
  have hbL := convex_isBounded_of_positive_finite_volume L isClosed_closure.measurableSet hcv.closure hL0 hLt
  have hc0 : (∫ x:E,x ∂normalizedVolume L)=0 := by rw [hLaw,hcenter]
  have hHL : hausdorffDist L B=H i := rfl
  have hLoc := hLocal L isClosed_closure hcv.closure hbL hVL.symm hc0 (hHL ▸ hsmall)
  let G := (∫ x:E,‖x‖^2 ∂normalizedVolume L)-(∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E))
  let P := (H i)^(((Module.finrank ℝ E:ℝ)+3)/2)
  have hP : 0<P := Real.rpow_pos_of_pos hp _
  change 0≤G ∧ (k-γ)*G≤VarianceCut.pairDistanceVariance (normalizedVolume L)-
    VarianceCut.pairDistanceVariance (unitBallProb:Measure E) at hLoc
  have hMR : unitMomentRatio (K i)=G/P := by unfold unitMomentRatio G P H; rw [hLaw]
  have hlow : D-ε/2≤unitMomentRatio (K i) := hlo (K i) hcv hV hSymi rfl
  have hVR : (k-γ)*unitMomentRatio (K i)≤unitVarianceRatio (K i) := by
    rw [hMR,←mul_div_assoc]
    unfold unitVarianceRatio
    rw [←hLaw]
    exact div_le_div_of_nonneg_right hLoc.2 hP.le
  have hhigh : unitMomentRatio (K i)<D+ε := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hγk)
    have hc' : C+3*k*ε/4≤(k-γ)*(D+ε) := by rw [hC]; nlinarith only [hγbound]
    have hf := hc'.trans (hm.trans hVR)
    nlinarith only [hf,hv,mul_pos hk hε]
  change dist (unitMomentRatio (K i)) D<ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_moment_ratio
