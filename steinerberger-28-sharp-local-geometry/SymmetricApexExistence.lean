/- SPDX-License-Identifier: MIT -/
import SymmetricApexPatchSaturation
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The strictly larger doubled inward coefficient rules out inward support
attainment for every symmetric asymptotically sharp family. -/
theorem symmetric_asymptotic_optimal_no_inward
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀))) :
    ∀ᶠ i in l, ¬∃ e:E,‖e‖=1 ∧ ∀ x∈closure (K i),⟪e,x⟫_ℝ≤1-unitHausdorff (K i) := by
  let H := fun i=>unitHausdorff (K i)
  let D := outwardSharpMomentCoefficient e₀
  let η := capCoefficient e₀-D
  have hη : 0<η := by
    unfold η
    apply sub_pos.mpr
    unfold D
    rw [outward_coefficient_agrees e₀ hd]
    have h := actual_inward_coefficient_gap e₀ hd
    have hC : 0≤capCoefficient e₀ := by unfold capCoefficient; dsimp only; positivity
    exact h.trans_le (by linarith)
  have hMom := symmetric_asymptotic_optimal_moment_ratio e₀ he₀ hd K hAdm hSym hPos hH hRatio
  have hClose := hMom.eventually (Iio_mem_nhds (show 2*D<2*D+η/2 by linarith))
  have hGap := symmetric_inward_branch_uniform_lower e₀ he₀ hd hη
  have hH' : Tendsto H l (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hH,hPos⟩
  filter_upwards [hH'.eventually hGap,hAdm,hSym,hPos,hClose] with i hg ha hs hp hc
  rintro ⟨e,he,hsup⟩
  rcases ha with ⟨hcv,hV,hcenter⟩
  let L := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVL : (volume:Measure E) B=(volume:Measure E) L := hV.trans hVol.symm
  have hL0 : (volume:Measure E) L≠0 := hVL.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hLt : (volume:Measure E) L≠∞ := hVL.symm.trans_ne measure_closedBall_lt_top.ne
  have hbL := convex_isBounded_of_positive_finite_volume L isClosed_closure.measurableSet hcv.closure hL0 hLt
  have hsL : originSymmetric L := originSymmetric_closure (K i) hs
  have hh := hg e he L isClosed_closure.measurableSet hbL hVL hsL hsup
  have hP : 0<(H i)^(((Module.finrank ℝ E:ℝ)+3)/2) := Real.rpow_pos_of_pos hp _
  have Hlow := (le_div_iff₀ hP).2 hh
  rw [hLaw] at Hlow
  change 2*capCoefficient e₀-η≤unitMomentRatio (K i) at Hlow
  unfold η at *
  linarith

/-- Every symmetric asymptotically optimal family eventually has two genuine
opposite attaining outward apex directions. -/
theorem symmetric_asymptotic_optimal_eventual_outward
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀))) :
    ∀ᶠ i in l, ∃ e:E,‖e‖=1 ∧ (1+unitHausdorff (K i))•e∈closure (K i) ∧
      (1+unitHausdorff (K i))•(-e)∈closure (K i) := by
  filter_upwards [symmetric_asymptotic_optimal_no_inward e₀ he₀ hd K hAdm hSym hPos hH hRatio,hAdm,hSym,hPos] with i hno ha hs hp
  rcases ha with ⟨hcv,hV,hcenter⟩
  let L := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVL : (volume:Measure E) B=(volume:Measure E) L := hV.trans hVol.symm
  have hL0 : (volume:Measure E) L≠0 := hVL.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hLt : (volume:Measure E) L≠∞ := hVL.symm.trans_ne measure_closedBall_lt_top.ne
  have hbL := convex_isBounded_of_positive_finite_volume L isClosed_closure.measurableSet hcv.closure hL0 hLt
  have hcL : IsCompact L := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbL⟩
  have hneL : L.Nonempty := by
    by_contra hn
    exact hL0 (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have H : 0<hausdorffDist L B := hp
  obtain ⟨_,_,hout|hin⟩ := compact_convex_hausdorff_annulus_dichotomy L hcL hcv.closure hneL H
  · obtain ⟨e,he,hap⟩ := hout
    refine ⟨e,he,hap,?_⟩
    rw [smul_neg]
    exact originSymmetric_closure (K i) hs _ hap
  · exact False.elim (hno hin)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_no_inward
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_eventual_outward
