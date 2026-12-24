/- SPDX-License-Identifier: MIT -/
import SymmetricDefectTest
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual weighted radial defect of a symmetric asymptotically sharp
family is the sum of two moving antipodal atoms in bounded-Lipschitz
tests, each of normalized mass D_d. Axes and tests can vary. -/
theorem symmetric_asymptotic_optimal_radial_defect_moving_atoms
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (f:ι→E→ℝ) (hf:∀ i,Continuous (f i)) {L M:ℝ} (hL:0≤L)
    (hLip:∀ i x y, |f i x-f i y|≤L*dist x y) (hSup:∀ i x, |f i x|≤M) :
    Tendsto (fun i=>radialDefectTest (closure (K i)) (unitHausdorff (K i)) (f i) -
      outwardSharpMomentCoefficient e₀*(f i (e i)+f i (-e i))) l (𝓝 0) := by
  let H := fun i=>unitHausdorff (K i)
  let D := outwardSharpMomentCoefficient e₀
  let F := fun i=>localAmbientPatchMoment (closure (K i)) (e i) (H i)
  let G := fun i=>localAmbientPatchMoment (closure (K i)) (-e i) (H i)
  let Rem := fun i=>symmetricAmbientPatchRemainderMoment (closure (K i)) (e i) (H i)
  let Err := fun i=>radialDefectTest (closure (K i)) (H i) (f i)-D*(f i (e i)+f i (-e i))
  obtain ⟨hF,hG,hRem⟩ := symmetric_asymptotic_optimal_patch_exhaustion e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  have hSQ : Tendsto (fun i=>Real.sqrt (H i)) l (𝓝 0) := by
    simpa [Function.comp_def, H] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
  let U := fun i=>(4*L*Real.sqrt (H i))*(F i+G i)+M*Rem i+M*|F i-D|+M*|G i-D|
  have hFErr : Tendsto (fun i=>|F i-D|) l (𝓝 0) := by
    have ht : Tendsto (fun i=>F i-D) l (𝓝 0) := by simpa [D] using hF.sub_const D
    simpa only [abs_zero,Function.comp_def] using continuous_abs.continuousAt.tendsto.comp ht
  have hGErr : Tendsto (fun i=>|G i-D|) l (𝓝 0) := by
    have ht : Tendsto (fun i=>G i-D) l (𝓝 0) := by simpa [D] using hG.sub_const D
    simpa only [abs_zero,Function.comp_def] using continuous_abs.continuousAt.tendsto.comp ht
  have hU : Tendsto U l (𝓝 0) := by
    have h1 := (hSQ.const_mul (4*L)).mul (hF.add hG)
    have h2 := hRem.const_mul M
    have h3 := hFErr.const_mul M
    have h4 := hGErr.const_mul M
    simpa [U] using ((h1.add h2).add h3).add h4
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  have hCmp : ∀ᶠ i in l, |Err i|≤U i := by
    filter_upwards [hAdm,hPos,hSmall] with i ha hp hs
    rcases ha with ⟨hcv,hV,hcenter⟩
    let C := closure (K i)
    let B := closedBall (0:E) 1
    obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
    have hVC : (volume:Measure E) B=(volume:Measure E) C := hV.trans hVol.symm
    have hC0 : (volume:Measure E) C≠0 := hVC.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    have hCt : (volume:Measure E) C≠∞ := hVC.symm.trans_ne measure_closedBall_lt_top.ne
    have hbC := convex_isBounded_of_positive_finite_volume C isClosed_closure.measurableSet hcv.closure hC0 hCt
    have hcC : IsCompact C := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbC⟩
    have hSep : 8*Real.sqrt (H i)<‖e i-(-e i)‖ := by
      rw [sub_neg_eq_add,←two_smul ℝ (e i),norm_smul,Real.norm_eq_abs,he i,mul_one]
      have H2 : |(2:ℝ)|=2 := by norm_num
      rw [H2]
      have hsq := Real.sq_sqrt hp.le
      nlinarith [Real.sqrt_nonneg (H i)]
    have hb := symmetric_radialDefectTest_patch_bound C hcC (e i) hp hSep (f i) (hf i) hL (hLip i) (hSup i)
    have heq : Err i=(radialDefectTest C (H i) (f i)-(f i (e i)*F i+f i (-e i)*G i))+
        f i (e i)*(F i-D)+f i (-e i)*(G i-D) := by unfold Err C; ring
    rw [heq]
    have hErrF : |f i (e i)*(F i-D)|≤M*|F i-D| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hSup i (e i)) (abs_nonneg _)
    have hErrG : |f i (-e i)*(G i-D)|≤M*|G i-D| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hSup i (-e i)) (abs_nonneg _)
    have hh := add_le_add ((abs_add_le _ _).trans (add_le_add hb hErrF)) hErrG
    exact (abs_add_le _ _).trans hh
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hm := Metric.tendsto_nhds.1 hU ε hε
  filter_upwards [hm,hCmp] with i hi hc
  rw [Real.dist_eq,sub_zero] at hi ⊢
  exact lt_of_le_of_lt hc (lt_of_le_of_lt (le_abs_self _) hi)

theorem symmetric_asymptotic_optimal_radial_defect_two_atoms
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀))) :
    ∃ e:ι→E, (∀ i,‖e i‖=1) ∧
      (∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i) ∧
        (1+unitHausdorff (K i))•(-e i)∈closure (K i)) ∧
      ∀ (f:ι→E→ℝ), (∀ i,Continuous (f i)) → ∀ {L M:ℝ}, 0≤L →
      (∀ i x y, |f i x-f i y|≤L*dist x y) → (∀ i x, |f i x|≤M) →
      Tendsto (fun i=>radialDefectTest (closure (K i)) (unitHausdorff (K i)) (f i) -
        outwardSharpMomentCoefficient e₀*(f i (e i)+f i (-e i))) l (𝓝 0) := by
  obtain ⟨e,he,hApex,_⟩ := symmetric_asymptotic_optimal_two_apex_localization e₀ he₀ hd K hAdm hSym hPos hH hRatio
  refine ⟨e,he,hApex,?_⟩
  intro f hf L M hL hLip hSup
  exact symmetric_asymptotic_optimal_radial_defect_moving_atoms e₀ he₀ hd K hAdm hSym hPos hH hRatio
    e he (hApex.mono fun _ hi=>hi.1) f hf hL hLip hSup

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_radial_defect_moving_atoms
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_radial_defect_two_atoms
