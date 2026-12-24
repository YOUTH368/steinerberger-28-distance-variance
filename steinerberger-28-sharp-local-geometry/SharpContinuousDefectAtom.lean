/- SPDX-License-Identifier: MIT -/
import SharpLocalizedContinuousTest
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If the chosen attaining directions converge, the leading actual
weighted radial defect converges to the point mass at that limit
against EVERY real continuous test, with no global boundedness
or Lipschitz assumption. The supports eventually remain compact. -/
theorem asymptotic_optimal_radial_defect_continuous_atom
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (a:E) (hea:Tendsto e l (𝓝 a))
    (f:E→ℝ) (hf:Continuous f) :
    Tendsto (fun i=>radialDefectTest (closure (K i)) (unitHausdorff (K i)) f) l
      (𝓝 (outwardSharpMomentCoefficient e₀*f a)) := by
  let H := fun i=>unitHausdorff (K i)
  let D := outwardSharpMomentCoefficient e₀
  let Patch := fun i=>localAmbientPatchMoment (closure (K i)) (e i) (H i)
  let Rem := fun i=>localAmbientPatchRemainderMoment (closure (K i)) (e i) (H i)
  have hMom := asymptotic_optimal_moment_ratio e₀ he₀ hd K hAdm hPos hH hRatio
  obtain ⟨hPatch,hRem⟩ := asymptotic_optimal_patch_exhaustion e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  have hSQ : Tendsto (fun i=>Real.sqrt (H i)) l (𝓝 0) := by
    simpa [Function.comp_def,H] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hcF : Continuous (fun x:E=>|f x-f a|) := by fun_prop
  have hb := ((isCompact_closedBall (0:E) 2).image hcF).bddAbove
  obtain ⟨M,hM⟩ := hb
  let M' := max M 1
  have hM' : 0<M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBound : ∀ x∈closedBall (0:E) 2, |f x-f a|≤M' := by
    intro x hx
    exact (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε/(4*(|D|+1))
  have hη : 0<η := by unfold η; positivity
  obtain ⟨δ,hδ,hδf⟩ := Metric.continuousAt_iff.1 (show ContinuousAt f a from hf.continuousAt) η hη
  have hSQsmall := hSQ.eventually (Iio_mem_nhds (show 0<δ/8 by positivity))
  have hEclose := Metric.tendsto_nhds.1 hea (δ/2) (by positivity)
  have hPc := hPatch.eventually (Iio_mem_nhds (show D < |D|+1 by linarith [le_abs_self D]))
  have hRc := hRem.eventually (Iio_mem_nhds (show 0<ε/(4*M') by positivity))
  have hMc := Metric.tendsto_nhds.1 hMom (ε/(4*(|f a|+1))) (by positivity)
  filter_upwards [hAdm,hPos,hSmall,hSQsmall,hEclose,hPc,hRc,hMc] with i ha hp hs hsq hec hpc hrc hmc
  rcases ha with ⟨hcv,hV,hcenter⟩
  let C := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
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
  have hCs : C⊆closedBall (0:E) 2 := hGeo.2.1.trans (closedBall_subset_closedBall (by change H i<1 at hs; linarith))
  have hBs : B⊆closedBall (0:E) 2 := closedBall_subset_closedBall (by norm_num)
  have hLoc : ∀ x∈localAmbientPatch C (e i) (H i), |f x-f a|≤η := by
    intro x hx
    have hxe : dist x (e i)≤4*Real.sqrt (H i) := hx.2
    have hxa : dist x a<δ := by
      have ht := dist_triangle x (e i) a
      change Real.sqrt (H i)<δ/8 at hsq
      linarith
    have hh := hδf hxa
    rw [Real.dist_eq] at hh
    exact hh.le
  have hRemBd : ∀ x∈((C\B)∪(B\C))\localAmbientPatch C (e i) (H i), |f x-f a|≤M' := by
    intro x hx
    rcases hx.1 with hx'|hx'
    · exact hBound x (hCs hx'.1)
    · exact hBound x (hBs hx'.1)
  have hDiff := radialDefectTest_general_constant_bound C hcC (e i) hp f hf (f a) η M' hLoc hRemBd
  have hOne := radialDefectTest_one_eq_moment C hcC hVC hp
  have hMR : radialDefectTest C (H i) (fun _=>1)=unitMomentRatio (K i) := by
    rw [hOne]
    unfold unitMomentRatio
    rw [hLaw]
    rfl
  rw [hMR] at hDiff
  have hB1 : η*Patch i≤ε/4 := by
    have hu : η*Patch i≤η*(|D|+1) := mul_le_mul_of_nonneg_left hpc.le hη.le
    have heq : η*(|D|+1)=ε/4 := by unfold η; field_simp
    linarith
  have hB2 : M'*Rem i≤ε/4 := by
    have hu : M'*Rem i≤M'*(ε/(4*M')) := mul_le_mul_of_nonneg_left hrc.le hM'.le
    have heq : M'*(ε/(4*M'))=ε/4 := by field_simp
    linarith
  rw [Real.dist_eq] at hmc
  have hB3 : |f a| * |unitMomentRatio (K i)-D|≤ε/4 := by
    have hup : |unitMomentRatio (K i)-D|≤ε/(4*(|f a|+1)) := hmc.le
    have ht := mul_le_mul_of_nonneg_left hup (abs_nonneg (f a))
    have hv : |f a| * (ε/(4*(|f a|+1)))≤ε/4 := by
      have hpos : 0<4*(|f a|+1) := by positivity
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hpos).2
      nlinarith
    exact ht.trans hv
  rw [Real.dist_eq]
  change |radialDefectTest C (H i) f-D*f a|<ε
  have hDecomp : radialDefectTest C (H i) f-D*f a =
    (radialDefectTest C (H i) f-f a*unitMomentRatio (K i))+f a*(unitMomentRatio (K i)-D) := by ring
  rw [hDecomp]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul]
  change |radialDefectTest C (H i) f-f a*unitMomentRatio (K i)|≤η*Patch i+M'*Rem i at hDiff
  linarith

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_radial_defect_continuous_atom
