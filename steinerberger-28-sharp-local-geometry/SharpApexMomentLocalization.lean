/- SPDX-License-Identifier: MIT -/
import OutwardAmbientLocalPatch
import SharpAsymptoticMomentSaturation
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized weighted radial moment lying outside the genuine radius
4√h patch of an attaining outward unit direction. -/
def localAmbientPatchRemainderMoment (K:Set E) (e:E) (h:ℝ) : ℝ :=
  (∫ x:E in ((K\closedBall 0 1)∪(closedBall 0 1\K))\localAmbientPatch K e h,
      |‖x‖^2-1|) /
    ((volume:Measure E).real (closedBall (0:E) 1)*h^(((Module.finrank ℝ E:ℝ)+3)/2))

/-- The genuine localized patch plus its exact complement exhaust the
actual normalized moment budget. Both terms are nonnegative. -/
theorem local_patch_remainder_eq_budget
    (K:Set E) (hc:IsCompact K) (hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K)
    (e:E) {h:ℝ} (hh:0<h) :
    0≤localAmbientPatchMoment K e h ∧ 0≤localAmbientPatchRemainderMoment K e h ∧
    localAmbientPatchMoment K e h+localAmbientPatchRemainderMoment K e h=
      ((∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1)))/
        h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let B := closedBall (0:E) 1
  let S := (K\B)∪(B\K)
  let U := localAmbientPatch K e h
  let A := (volume:Measure E).real B
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  let φ : E→ℝ := fun x=>|‖x‖^2-1|
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hK := hc.isClosed.measurableSet
  have hS : MeasurableSet S := (hK.diff hB).union (hB.diff hK)
  have hU : MeasurableSet U := hS.inter isClosed_closedBall.measurableSet
  have hbS : Bornology.IsBounded S :=
    (hc.isBounded.subset sdiff_subset).union (isBounded_closedBall.subset sdiff_subset)
  have hSfin : (volume:Measure E) S≠∞ := hbS.measure_lt_top.ne
  obtain ⟨R,hR⟩ := hbS.subset_closedBall (0:E)
  have hIntSq : IntegrableOn (fun x:E=>‖x‖^2) S volume := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall S hS 0 R hR hSfin
  have hInt : IntegrableOn φ S volume := (hIntSq.sub (integrableOn_const hSfin)).abs
  have hUsub : U⊆S := inter_subset_left
  have hSplit := setIntegral_sdiff hU hInt hUsub
  have hEq := weighted_symmdiff_eq_normalized_defect K hK hc.isBounded hV
  let G := (∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂normalizedVolume B)
  change (∫ x:E in S,φ x)=A*G at hEq
  have hU0 : 0≤∫ x:E in U,φ x := integral_nonneg (fun x=>abs_nonneg _)
  have hRem0 : 0≤∫ x:E in S\U,φ x := integral_nonneg (fun x=>abs_nonneg _)
  change 0≤(∫ x:E in U,φ x)/(A*P) ∧
    0≤(∫ x:E in S\U,φ x)/(A*P) ∧
    (∫ x:E in U,φ x)/(A*P)+(∫ x:E in S\U,φ x)/(A*P)=G/P
  refine ⟨div_nonneg hU0 (mul_nonneg hA.le hP.le),
    div_nonneg hRem0 (mul_nonneg hA.le hP.le),?_⟩
  rw [hSplit,hEq,←add_div]
  have hnum : (∫ x:E in U,φ x)+(A*G-(∫ x:E in U,φ x))=A*G := by ring
  rw [hnum]
  field_simp

/-- All leading radial defect mass is concentrated in the genuine local
outward patch of radius 4√h around ANY attaining direction. The exact
complement contributes o(h^((d+3)/2)); axes may vary arbitrarily. -/
theorem asymptotic_optimal_patch_exhaustion
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>localAmbientPatchMoment (closure (K i)) (e i) (unitHausdorff (K i)))
      l (𝓝 (outwardSharpMomentCoefficient e₀)) ∧
    Tendsto (fun i=>localAmbientPatchRemainderMoment (closure (K i)) (e i) (unitHausdorff (K i)))
      l (𝓝 0) := by
  let H := fun i=>unitHausdorff (K i)
  let D := outwardSharpMomentCoefficient e₀
  let E₀ := outwardMomentErrorCoefficient e₀
  let F := fun i=>localAmbientPatchMoment (closure (K i)) (e i) (H i)
  let Rem := fun i=>localAmbientPatchRemainderMoment (closure (K i)) (e i) (H i)
  have hMom := asymptotic_optimal_moment_ratio e₀ he₀ hd K hAdm hPos hH hRatio
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  have hBoth : ∀ᶠ i in l,
      D-H i*E₀≤F i ∧ 0≤Rem i ∧ F i+Rem i=unitMomentRatio (K i) := by
    filter_upwards [hAdm,hPos,hSmall,hApex] with i ha hp hs hap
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
    obtain ⟨_,hRem,hBudget⟩ := local_patch_remainder_eq_budget L hcL hVL (e i) hp
    rw [hLaw] at hBudget
    exact ⟨hLow,hRem,hBudget⟩
  have hE : Tendsto (fun i=>H i*E₀) l (𝓝 0) := by simpa using hH.mul_const E₀
  have hLowLim : Tendsto (fun i=>D-H i*E₀) l (𝓝 D) := by simpa using hE.const_sub D
  have hLow := hBoth.mono fun _ hi=>hi.1
  have hHigh : ∀ᶠ i in l,F i≤unitMomentRatio (K i) := hBoth.mono fun _ hi=>by linarith [hi.2.1,hi.2.2]
  have hF : Tendsto F l (𝓝 D) := tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLim hMom hLow hHigh
  refine ⟨hF,?_⟩
  have H' : Tendsto (fun i=>unitMomentRatio (K i)-F i) l (𝓝 0) := by simpa [D] using hMom.sub hF
  apply H'.congr'
  filter_upwards [hBoth] with i hi
  linarith [hi.2.2]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.local_patch_remainder_eq_budget
#print axioms SharpMomentGeometry.asymptotic_optimal_patch_exhaustion
