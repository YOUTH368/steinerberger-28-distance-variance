/- SPDX-License-Identifier: MIT -/
import OutwardDisjointPatchBudget
import SharpAsymptoticMomentSaturation
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Any two attaining outward axes of any asymptotically optimal family
eventually differ by at most eight square-root heights. If farther
apart, two truly disjoint localized patches would each consume the
entire leading radial moment budget, contradicting saturation. -/
theorem asymptotic_optimal_apex_axis_separation_bound
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀))) :
    ∀ᶠ i in l, ∀ e f:E, ‖e‖=1 → ‖f‖=1 →
      (1+unitHausdorff (K i))•e∈closure (K i) →
      (1+unitHausdorff (K i))•f∈closure (K i) →
      ‖e-f‖≤8*Real.sqrt (unitHausdorff (K i)) := by
  let H := fun i=>unitHausdorff (K i)
  let D := outwardSharpMomentCoefficient e₀
  let E₀ := outwardMomentErrorCoefficient e₀
  have hMom := asymptotic_optimal_moment_ratio e₀ he₀ hd K hAdm hPos hH hRatio
  have hD : 0<D := by
    have hk := unitVarianceConversionFactor_pos e₀ he₀ hd
    have hP := sharp_unit_coefficient_positive e₀ he₀ hd
    change 0<unitVarianceConversionFactor E*D at hP
    exact pos_of_mul_pos_right hP hk.le
  have hE : Tendsto (fun i=>H i*E₀) l (𝓝 0) := by
    have H' := hH.mul_const E₀
    simpa using H'
  have hEsmall := hE.eventually (Iio_mem_nhds (show 0<D/4 by positivity))
  have hMsmall := hMom.eventually (Iio_mem_nhds (show D<D+D/4 by linarith))
  have hHsmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  filter_upwards [hAdm,hPos,hEsmall,hMsmall,hHsmall] with i ha hp herr hm hs
  intro e f he hf hApexE hApexF
  by_contra! hsep
  rcases ha with ⟨hcv,hV,hcenter⟩
  let L := closure (K i)
  let B := closedBall (0:E) 1
  let h := H i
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
  have hGeo := compact_convex_hausdorff_annulus_dichotomy L hcL hcv.closure hneL (hHL ▸ hp)
  dsimp only at hGeo
  rw [hHL] at hGeo
  have hPatchE := actual_local_patch_moment_lower L hcL hcv.closure hd e he hp hs.le hGeo.1 hGeo.2.1 hApexE
  have hPatchF := actual_local_patch_moment_lower L hcL hcv.closure hd f hf hp hs.le hGeo.1 hGeo.2.1 hApexF
  rw [outward_coefficient_direction_independent e e₀ he he₀,outward_error_direction_independent e e₀ he he₀] at hPatchE
  rw [outward_coefficient_direction_independent f e₀ hf he₀,outward_error_direction_independent f e₀ hf he₀] at hPatchF
  have hBudget := local_patch_pair_budget L hcL hVL e f hp hsep
  rw [hLaw] at hBudget
  change localAmbientPatchMoment L e h+localAmbientPatchMoment L f h≤unitMomentRatio (K i) at hBudget
  change D-h*E₀≤localAmbientPatchMoment L e h at hPatchE
  change D-h*E₀≤localAmbientPatchMoment L f h at hPatchF
  change h*E₀<D/4 at herr
  linarith only [hPatchE,hPatchF,hBudget,herr,hm,hD]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_apex_axis_separation_bound
