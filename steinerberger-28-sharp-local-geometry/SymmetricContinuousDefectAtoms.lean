/- SPDX-License-Identifier: MIT -/
import SymmetricContinuousDefectTest
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If the moving attaining directions converge then every continuous
test of actual weighted radial defect converges to the two opposite
fixed atoms. No global test boundedness or Lipschitz assumption. -/
theorem symmetric_asymptotic_optimal_radial_defect_continuous_atoms
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (a:E) (hea:Tendsto e l (𝓝 a))
    (f:E→ℝ) (hf:Continuous f) :
    Tendsto (fun i=>radialDefectTest (closure (K i)) (unitHausdorff (K i)) f) l
      (𝓝 (outwardSharpMomentCoefficient e₀*(f a+f (-a)))) := by
  let H := fun i=>unitHausdorff (K i)
  let D := outwardSharpMomentCoefficient e₀
  let F := fun i=>localAmbientPatchMoment (closure (K i)) (e i) (H i)
  let G := fun i=>localAmbientPatchMoment (closure (K i)) (-e i) (H i)
  let Rem := fun i=>symmetricAmbientPatchRemainderMoment (closure (K i)) (e i) (H i)
  obtain ⟨hF,hG,hRem⟩ := symmetric_asymptotic_optimal_patch_exhaustion e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  have hSQ : Tendsto (fun i=>Real.sqrt (H i)) l (𝓝 0) := by
    simpa [Function.comp_def, H] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  have hcF : Continuous (fun x:E=>|f x|) := by fun_prop
  have hb := ((isCompact_closedBall (0:E) 2).image hcF).bddAbove
  obtain ⟨M,hM⟩ := hb
  let M' := max M 1
  have hM' : 0<M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBound : ∀ x∈closedBall (0:E) 2, |f x|≤M' := by
    intro x hx
    exact (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε/(8*(|D|+1))
  have hη : 0<η := by unfold η; positivity
  obtain ⟨δp,hδp,hδpf⟩ := Metric.continuousAt_iff.1 (show ContinuousAt f a from hf.continuousAt) η hη
  obtain ⟨δn,hδn,hδnf⟩ := Metric.continuousAt_iff.1 (show ContinuousAt f (-a) from hf.continuousAt) η hη
  let δ := min δp δn
  have hδ : 0<δ := lt_min hδp hδn
  have hSQsmall := hSQ.eventually (Iio_mem_nhds (show 0<δ/8 by positivity))
  have hEclose := Metric.tendsto_nhds.1 hea (δ/2) (by positivity)
  have hNeg : Tendsto (fun i=> -e i) l (𝓝 (-a)) := hea.neg
  have hNclose := Metric.tendsto_nhds.1 hNeg (δ/2) (by positivity)
  have hFc := hF.eventually (Iio_mem_nhds (show D < |D|+1 by linarith [le_abs_self D]))
  have hGc := hG.eventually (Iio_mem_nhds (show D < |D|+1 by linarith [le_abs_self D]))
  have hRc := hRem.eventually (Iio_mem_nhds (show 0<ε/(8*M') by positivity))
  have hFM := Metric.tendsto_nhds.1 hF (ε/(8*(|f a|+1))) (by positivity)
  have hGM := Metric.tendsto_nhds.1 hG (ε/(8*(|f (-a)|+1))) (by positivity)
  filter_upwards [hAdm,hPos,hSmall,hSQsmall,hEclose,hNclose,hFc,hGc,hRc,hFM,hGM]
    with i ha hp hs hsq hec hnc hfc hgc hrc hfm hgm
  rcases ha with ⟨hcv,hV,hcenter⟩
  let C := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVC : (volume:Measure E) B=(volume:Measure E) C := hV.trans hVol.symm
  have hC0 : (volume:Measure E) C≠0 := hVC.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hCt : (volume:Measure E) C≠∞ := hVC.symm.trans_ne measure_closedBall_lt_top.ne
  have hbC := convex_isBounded_of_positive_finite_volume C isClosed_closure.measurableSet hcv.closure hC0 hCt
  have hcC : IsCompact C := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbC⟩
  have hneC : C.Nonempty := by
    by_contra hn
    exact hC0 (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have hHC : hausdorffDist C B=H i := rfl
  have hGeo := compact_convex_hausdorff_annulus_dichotomy C hcC hcv.closure hneC (hHC ▸ hp)
  dsimp only at hGeo
  rw [hHC] at hGeo
  have hCs : C⊆closedBall (0:E) 2 := hGeo.2.1.trans (closedBall_subset_closedBall (by change H i<1/64 at hs; linarith))
  have hBs : B⊆closedBall (0:E) 2 := closedBall_subset_closedBall (by norm_num)
  have hLocP : ∀ x∈localAmbientPatch C (e i) (H i), |f x-f a|≤η := by
    intro x hx
    have hxe : dist x (e i)≤4*Real.sqrt (H i) := hx.2
    have hxa : dist x a<δp := by
      have ht := dist_triangle x (e i) a
      change Real.sqrt (H i)<δ/8 at hsq
      linarith [(min_le_left δp δn : δ≤δp)]
    have hh := hδpf hxa
    rw [Real.dist_eq] at hh
    exact hh.le
  have hLocN : ∀ x∈localAmbientPatch C (-e i) (H i), |f x-f (-a)|≤η := by
    intro x hx
    have hxe : dist x (-e i)≤4*Real.sqrt (H i) := hx.2
    have hxa : dist x (-a)<δn := by
      have ht := dist_triangle x (-e i) (-a)
      change Real.sqrt (H i)<δ/8 at hsq
      linarith [(min_le_right δp δn : δ≤δn)]
    have hh := hδnf hxa
    rw [Real.dist_eq] at hh
    exact hh.le
  have hBd : ∀ x∈((C\B)∪(B\C)), |f x|≤M' := by
    rintro x (hx|hx)
    · exact hBound x (hCs hx.1)
    · exact hBound x (hBs hx.1)
  have hSep : 8*Real.sqrt (H i)<‖e i-(-e i)‖ := by
    rw [sub_neg_eq_add,←two_smul ℝ (e i),norm_smul,Real.norm_eq_abs,he i,mul_one]
    have H2 : |(2:ℝ)|=2 := by norm_num
    rw [H2]
    have hsq := Real.sq_sqrt hp.le
    nlinarith [Real.sqrt_nonneg (H i)]
  have hDiff := symmetric_radialDefectTest_general_bound C hcC (e i) hp hSep f hf (f a) (f (-a)) η M' hLocP hLocN hBd
  have hB1 : η*(F i+G i)≤ε/4 := by
    have hu : η*(F i+G i)≤η*(2*(|D|+1)) := mul_le_mul_of_nonneg_left (by linarith [hfc.le,hgc.le]) hη.le
    have heq : η*(2*(|D|+1))=ε/4 := by unfold η; field_simp; ring
    linarith
  have hB2 : M'*Rem i≤ε/8 := by
    have hu : M'*Rem i≤M'*(ε/(8*M')) := mul_le_mul_of_nonneg_left hrc.le hM'.le
    have heq : M'*(ε/(8*M'))=ε/8 := by field_simp
    linarith
  rw [Real.dist_eq] at hfm hgm
  have hAux (b q:ℝ) (hbq:|q-D|≤ε/(8*(|b|+1))) :
      |b| *|q-D|≤ε/8 := by
    have ht := mul_le_mul_of_nonneg_left hbq (abs_nonneg b)
    have hv : |b| *(ε/(8*(|b|+1)))≤ε/8 := by
      have hpos : 0<8*(|b|+1) := by positivity
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hpos).2
      nlinarith
    exact ht.trans hv
  have hB3 := hAux (f a) (F i) hfm.le
  have hB4 := hAux (f (-a)) (G i) hgm.le
  rw [Real.dist_eq]
  change |radialDefectTest C (H i) f-D*(f a+f (-a))|<ε
  have hDecomp : radialDefectTest C (H i) f-D*(f a+f (-a)) =
    (radialDefectTest C (H i) f-(f a*F i+f (-a)*G i))+f a*(F i-D)+f (-a)*(G i-D) := by ring
  rw [hDecomp]
  apply lt_of_le_of_lt (abs_add_le _ _)
  have hh := add_le_add ((abs_add_le _ _).trans (add_le_add hDiff (show |f a*(F i-D)|≤ε/8 by rw [abs_mul]; exact hB3))) (show |f (-a)*(G i-D)|≤ε/8 by rw [abs_mul]; exact hB4)
  change |radialDefectTest C (H i) f-(f a*F i+f (-a)*G i)|≤η*(F i+G i)+M'*Rem i at hDiff
  linarith

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_radial_defect_continuous_atoms
