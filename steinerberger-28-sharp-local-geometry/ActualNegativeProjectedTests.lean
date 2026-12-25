/- SPDX-License-Identifier: MIT -/
import MovingNormalizedSetIntegrals
import NegativeProjectedSymmDiffActual
import ProjectedNegativeMeasurable
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual projected set at positive scale has finite transverse Haar
measure: its continuous chart description lies in the disk of radius 1/√h. -/
theorem projectedNegativeRadialSet_volume_lt_top
    (C:Set E) (e:E) (he:‖e‖=1) {h τ:ℝ} (hh:0<h) :
    (volume:Measure (ℝ∙e)ᗮ) (projectedNegativeRadialSet C e he h τ)<∞ := by
  have hsub : projectedNegativeRadialSet C e he h τ⊆
      closedBall (0:(ℝ∙e)ᗮ) (1/Real.sqrt h) := by
    intro y hy
    rw [projectedNegativeRadialSet_eq_chart_preimage C e he hh] at hy
    have hy' : h*‖y‖^2≤1 := hy.1
    rw [mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg y) (by positivity)).1
    rw [div_pow,one_pow,Real.sq_sqrt hh.le]
    apply (le_div_iff₀ hh).2
    simpa only [mul_comm] using hy'
  exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

/-- Transfer of normalized symmetric-difference convergence for projected
negative regions to normalized integrals of bounded Borel tests on the
same moving transverse space at each index. -/
theorem projected_negative_tests_of_symmDiff_limit
    {ι:Type*} {l:Filter ι}
    (K:ι→Set E) (e:ι→E) (he:∀ i,‖e i‖=1) (H:ι→ℝ)
    (hPos:∀ᶠ i in l,0<H i) (T τ:ℝ)
    (f:∀ i,((ℝ∙e i)ᗮ)→ℝ) (M:ℝ) (hM:0≤M)
    (hBound:∀ᶠ i in l,Measurable (f i) ∧ ∀ x,|f i x|≤M)
    (hV:Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real
      (projectedNegativeRadialSet (closure (K i)) (e i) (he i) (H i) τ ∆
        radialAnnulus (calibratedNegativeInnerRadius T τ) (calibratedNegativeOuterRadius T τ))/
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0)) :
    Tendsto (fun i=>
      ((∫ x in projectedNegativeRadialSet (closure (K i)) (e i) (he i) (H i) τ,f i x) -
        (∫ x in radialAnnulus (calibratedNegativeInnerRadius T τ)
          (calibratedNegativeOuterRadius T τ),f i x))/
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0) := by
  let X : ι → Type _ := fun i=>↥((ℝ∙e i)ᗮ)
  let S := fun i=>projectedNegativeRadialSet (closure (K i)) (e i) (he i) (H i) τ
  let A : ∀ i, Set (X i) := fun _i=>radialAnnulus (calibratedNegativeInnerRadius T τ)
      (calibratedNegativeOuterRadius T τ)
  let D := fun i=>(volume:Measure (X i)).real (closedBall 0 1)
  have hD : ∀ᶠ i in l,0<D i := Eventually.of_forall (fun i=>
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:(X i)) zero_lt_one).ne'
      measure_closedBall_lt_top.ne)
  have hData : ∀ᶠ i in l,MeasurableSet (S i) ∧ MeasurableSet (A i) ∧
      (volume:Measure (X i)) (S i)<∞ ∧ (volume:Measure (X i)) (A i)<∞ ∧
      Measurable (f i) ∧ ∀ x∈S i∪A i,|f i x|≤M := by
    filter_upwards [hPos,hBound] with i hp hb
    have hAm : MeasurableSet (A i) := by
      unfold A
      rw [radialAnnulus_eq_closedBall_sdiff_ball]
      exact measurableSet_closedBall.diff measurableSet_ball
    have hAf : (volume:Measure (X i)) (A i)<∞ := by
      unfold A
      rw [radialAnnulus_eq_closedBall_sdiff_ball]
      exact (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
    exact ⟨measurableSet_actual_projectedNegativeRadialSet (K i) (e i) (he i) hp,
      hAm,projectedNegativeRadialSet_volume_lt_top (closure (K i)) (e i) (he i) hp,
      hAf,hb.1,fun x _=>hb.2 x⟩
  exact moving_normalized_setIntegral_diff_tendsto X (fun _=>volume)
    S A f D M hM hD hData hV

/-- Actual global projected negative radial regions: bounded Borel test
integrals asymptotically agree with their calibrated annular integrals. -/
theorem asymptotic_optimal_projected_negative_bounded_tests
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)))
    (f:∀ i,((ℝ∙e i)ᗮ)→ℝ) (M:ℝ) (hM:0≤M)
    (hBound:∀ᶠ i in l,Measurable (f i) ∧ ∀ x,|f i x|≤M) :
    let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
    Tendsto (fun i=>
      ((∫ x in projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ,f i x) -
        (∫ x in radialAnnulus (calibratedNegativeInnerRadius T τ)
          (calibratedNegativeOuterRadius T τ),f i x))/
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0) :=
  projected_negative_tests_of_symmDiff_limit K e he (fun i=>unitHausdorff (K i))
    hPos _ τ f M hM hBound
    (asymptotic_optimal_projected_negative_symmDiff_limit e₀ he₀ hd K hAdm hPos hH hRatio e he hApex hτ hτD)

/-- Same actual test-integral comparison on each chosen oriented hemisphere
of the centrally symmetric sharp class. -/
theorem symmetric_asymptotic_optimal_projected_negative_bounded_tests
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)))
    (f:∀ i,((ℝ∙e i)ᗮ)→ℝ) (M:ℝ) (hM:0≤M)
    (hBound:∀ᶠ i in l,Measurable (f i) ∧ ∀ x,|f i x|≤M) :
    let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
    Tendsto (fun i=>
      ((∫ x in projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ,f i x) -
        (∫ x in radialAnnulus (calibratedNegativeInnerRadius T τ)
          (calibratedNegativeOuterRadius T τ),f i x))/
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0) :=
  projected_negative_tests_of_symmDiff_limit K e he (fun i=>unitHausdorff (K i))
    hPos _ τ f M hM hBound
    (symmetric_asymptotic_optimal_projected_negative_symmDiff_limit e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex hτ hτD)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.projectedNegativeRadialSet_volume_lt_top
#print axioms SharpMomentGeometry.projected_negative_tests_of_symmDiff_limit
#print axioms SharpMomentGeometry.asymptotic_optimal_projected_negative_bounded_tests
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_projected_negative_bounded_tests
