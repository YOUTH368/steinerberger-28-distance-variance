/- SPDX-License-Identifier: MIT -/
import SymmetricApexPatchBudget
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- All leading radial defect mass of an asymptotically sharp symmetric family
is concentrated in its two opposite genuine local outward patches of radius
4√h, each with mass D_d. The exact complement contributes o(h^((d+3)/2));
axes may vary arbitrarily. -/
theorem symmetric_asymptotic_optimal_patch_exhaustion
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>localAmbientPatchMoment (closure (K i)) (e i) (unitHausdorff (K i)))
      l (𝓝 (outwardSharpMomentCoefficient e₀)) ∧
    Tendsto (fun i=>localAmbientPatchMoment (closure (K i)) (-e i) (unitHausdorff (K i)))
      l (𝓝 (outwardSharpMomentCoefficient e₀)) ∧
    Tendsto (fun i=>symmetricAmbientPatchRemainderMoment (closure (K i)) (e i) (unitHausdorff (K i)))
      l (𝓝 0) := by
  let H := fun i=>unitHausdorff (K i)
  let D := outwardSharpMomentCoefficient e₀
  let E₀ := outwardMomentErrorCoefficient e₀
  let F := fun i=>localAmbientPatchMoment (closure (K i)) (e i) (H i)
  let FN := fun i=>localAmbientPatchMoment (closure (K i)) (-e i) (H i)
  let Rem := fun i=>symmetricAmbientPatchRemainderMoment (closure (K i)) (e i) (H i)
  have hMom := symmetric_asymptotic_optimal_moment_ratio e₀ he₀ hd K hAdm hSym hPos hH hRatio
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  have hBoth : ∀ᶠ i in l,
      D-H i*E₀≤F i ∧ D-H i*E₀≤FN i ∧ 0≤Rem i ∧ F i+FN i+Rem i=unitMomentRatio (K i) := by
    filter_upwards [hAdm,hSym,hPos,hSmall,hApex] with i ha hsi hp hs hap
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
    have hHL : hausdorffDist L B=H i := rfl
    have hGeo := compact_convex_hausdorff_annulus_dichotomy L hcL hcv.closure hneL (hHL ▸ hp)
    dsimp only at hGeo
    rw [hHL] at hGeo
    have hLow := actual_local_patch_moment_lower L hcL hcv.closure hd (e i) (he i) hp hs.le hGeo.1 hGeo.2.1 hap
    rw [outward_coefficient_direction_independent (e i) e₀ (he i) he₀,
      outward_error_direction_independent (e i) e₀ (he i) he₀] at hLow
    have hnegi : ‖-e i‖=1 := by simpa only [norm_neg] using he i
    have hapN : (1+H i)•(-e i)∈L := by
      rw [smul_neg]
      exact originSymmetric_closure (K i) hsi _ hap
    have hLowN := actual_local_patch_moment_lower L hcL hcv.closure hd (-e i) hnegi hp hs.le hGeo.1 hGeo.2.1 hapN
    rw [outward_coefficient_direction_independent (-e i) e₀ hnegi he₀,
      outward_error_direction_independent (-e i) e₀ hnegi he₀] at hLowN
    have hSep : 8*Real.sqrt (H i)<‖e i-(-e i)‖ := by
      rw [sub_neg_eq_add,←two_smul ℝ (e i),norm_smul,Real.norm_eq_abs,he i,mul_one]
      have H2 : |(2:ℝ)|=2 := by norm_num
      rw [H2]
      have hsq := Real.sq_sqrt hp.le
      nlinarith [Real.sqrt_nonneg (H i)]
    obtain ⟨hRem,hBudget⟩ := symmetric_patch_remainder_eq_budget L hcL hVL (e i) hp hSep
    rw [hLaw] at hBudget
    exact ⟨hLow,hLowN,hRem,hBudget⟩
  have hE : Tendsto (fun i=>H i*E₀) l (𝓝 0) := by simpa using hH.mul_const E₀
  have hLowLim : Tendsto (fun i=>D-H i*E₀) l (𝓝 D) := by simpa using hE.const_sub D
  have hLow := hBoth.mono fun _ hi=>hi.1
  have hLowN := hBoth.mono fun _ hi=>hi.2.1
  have hHigh : ∀ᶠ i in l,F i≤unitMomentRatio (K i)-(D-H i*E₀) :=
    hBoth.mono fun _ hi=>by linarith [hi.2.1,hi.2.2.1,hi.2.2.2]
  have hHighN : ∀ᶠ i in l,FN i≤unitMomentRatio (K i)-(D-H i*E₀) :=
    hBoth.mono fun _ hi=>by linarith [hi.1,hi.2.2.1,hi.2.2.2]
  have hHighLim : Tendsto (fun i=>unitMomentRatio (K i)-(D-H i*E₀)) l (𝓝 D) := by
    have hh : 2*D-D=D := by ring
    change Tendsto (fun i=>unitMomentRatio (K i)) l (𝓝 (2*D)) at hMom
    simpa only [hh] using hMom.sub hLowLim
  have hF : Tendsto F l (𝓝 D) := tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLim hHighLim hLow hHigh
  have hFN : Tendsto FN l (𝓝 D) := tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLim hHighLim hLowN hHighN
  refine ⟨hF,hFN,?_⟩
  have H' : Tendsto (fun i=>unitMomentRatio (K i)-F i-FN i) l (𝓝 0) := by
    have heq : 2*D-D-D=0 := by ring
    change Tendsto (fun i=>unitMomentRatio (K i)) l (𝓝 (2*D)) at hMom
    simpa only [heq] using (hMom.sub hF).sub hFN
  apply H'.congr'
  filter_upwards [hBoth] with i hi
  linarith [hi.2.2.2]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_patch_exhaustion
