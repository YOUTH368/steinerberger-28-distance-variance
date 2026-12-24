/- SPDX-License-Identifier: MIT -/
import SharpApexDefectTest
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform bounded-Lipschitz convergence of the leading actual weighted
radial defect to a moving point mass at any attaining outward unit axis.
The tests themselves may vary with the index, with common bounds. -/
theorem asymptotic_optimal_radial_defect_moving_atom
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (f:ι→E→ℝ) (hf:∀ i,Continuous (f i)) {L M:ℝ} (hL:0≤L)
    (hLip:∀ i x y, |f i x-f i y|≤L*dist x y) (hSup:∀ i x, |f i x|≤M) :
    Tendsto (fun i=>radialDefectTest (closure (K i)) (unitHausdorff (K i)) (f i) -
      outwardSharpMomentCoefficient e₀*f i (e i)) l (𝓝 0) := by
  let H := fun i=>unitHausdorff (K i)
  let D := outwardSharpMomentCoefficient e₀
  let Patch := fun i=>localAmbientPatchMoment (closure (K i)) (e i) (H i)
  let Rem := fun i=>localAmbientPatchRemainderMoment (closure (K i)) (e i) (H i)
  let Err := fun i=>radialDefectTest (closure (K i)) (H i) (f i)-D*f i (e i)
  have hMom := asymptotic_optimal_moment_ratio e₀ he₀ hd K hAdm hPos hH hRatio
  obtain ⟨hPatch,hRem⟩ := asymptotic_optimal_patch_exhaustion e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  have hSQ : Tendsto (fun i=>Real.sqrt (H i)) l (𝓝 0) := by
    simpa [Function.comp_def, H] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
  let U := fun i=>(4*L*Real.sqrt (H i))*Patch i+(2*M)*Rem i+M*|unitMomentRatio (K i)-D|
  have hLowErr : Tendsto (fun i=>|unitMomentRatio (K i)-D|) l (𝓝 0) := by
    have ht : Tendsto (fun i=>unitMomentRatio (K i)-D) l (𝓝 0) := by simpa [D] using hMom.sub_const D
    simpa only [abs_zero,Function.comp_def] using continuous_abs.continuousAt.tendsto.comp ht
  have hU : Tendsto U l (𝓝 0) := by
    have h1 := ((hSQ.const_mul (4*L)).mul hPatch)
    have h2 := hRem.const_mul (2*M)
    have h3 := hLowErr.const_mul M
    simpa [U] using (h1.add h2).add h3
  have hCmp : ∀ᶠ i in l, |Err i|≤U i := by
    filter_upwards [hAdm,hPos] with i ha hp
    rcases ha with ⟨hcv,hV,hcenter⟩
    let C := closure (K i)
    let B := closedBall (0:E) 1
    obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
    have hVC : (volume:Measure E) B=(volume:Measure E) C := hV.trans hVol.symm
    have hC0 : (volume:Measure E) C≠0 := hVC.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    have hCt : (volume:Measure E) C≠∞ := hVC.symm.trans_ne measure_closedBall_lt_top.ne
    have hbC := convex_isBounded_of_positive_finite_volume C isClosed_closure.measurableSet hcv.closure hC0 hCt
    have hcC : IsCompact C := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbC⟩
    have hbd := radialDefectTest_sub_const_bound C hcC (e i) hp (f i) (hf i) hL (hLip i) (hSup i)
    have hOne : radialDefectTest C (H i) (fun _=>1)=unitMomentRatio (K i) := by
      have hA : 0<(volume:Measure E).real B := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
      have hEq := weighted_symmdiff_eq_normalized_defect C isClosed_closure.measurableSet hbC hVC
      let G := (∫ x:E,‖x‖^2 ∂normalizedVolume C)-(∫ x:E,‖x‖^2 ∂normalizedVolume B)
      let P := (H i)^(((Module.finrank ℝ E:ℝ)+3)/2)
      change (∫ x:E in ((C\B)∪(B\C)),|‖x‖^2-1|)=(volume:Measure E).real B*G at hEq
      have hP : 0<P := Real.rpow_pos_of_pos hp _
      unfold radialDefectTest
      simp only [one_mul]
      change (∫ x:E in ((C\B)∪(B\C)),|‖x‖^2-1|)/((volume:Measure E).real B*P)=unitMomentRatio (K i)
      rw [hEq]
      have hMR : unitMomentRatio (K i)=G/P := by unfold unitMomentRatio G P H; rw [hLaw]; rfl
      rw [hMR]
      field_simp
    rw [hOne] at hbd
    have heq : Err i=(radialDefectTest C (H i) (f i)-f i (e i)*unitMomentRatio (K i))+
        f i (e i)*(unitMomentRatio (K i)-D) := by unfold Err C; ring
    rw [heq]
    calc
      |_|≤|radialDefectTest C (H i) (f i)-f i (e i)*unitMomentRatio (K i)|+
        |f i (e i)*(unitMomentRatio (K i)-D)| := abs_add_le _ _
      _≤U i := by
        rw [abs_mul]
        exact add_le_add hbd (mul_le_mul_of_nonneg_right (hSup i (e i)) (abs_nonneg _))
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hm := Metric.tendsto_nhds.1 hU ε hε
  filter_upwards [hm,hCmp] with i hi hc
  rw [Real.dist_eq,sub_zero] at hi ⊢
  exact lt_of_le_of_lt hc (lt_of_le_of_lt (le_abs_self _) hi)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_radial_defect_moving_atom
