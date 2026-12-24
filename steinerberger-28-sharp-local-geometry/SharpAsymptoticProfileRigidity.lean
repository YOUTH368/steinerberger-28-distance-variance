/- SPDX-License-Identifier: MIT -/
import SharpVarianceResidualUniform
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every genuine asymptotically optimal convex family is eventually
free of an attaining inward supporting-plane branch. -/
theorem asymptotic_optimal_no_inward
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀))) :
    ∀ᶠ i in l, ¬∃ e:E,‖e‖=1 ∧ ∀ x∈closure (K i),⟪e,x⟫_ℝ≤1-unitHausdorff (K i) := by
  obtain ⟨η,hη,hGap⟩ := uniform_inward_variance_strict_gap e₀ he₀ hd
  have hH' : Tendsto (fun i=>unitHausdorff (K i)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hH,hPos⟩
  have hClose := hRatio.eventually (Iio_mem_nhds (show sharpUnitCoefficient e₀<
    sharpUnitCoefficient e₀+η by linarith))
  filter_upwards [hH'.eventually hGap,hAdm,hClose] with i hGap' ha hv
  intro hIn
  have hh := hGap' (K i) ha rfl hIn
  exact (not_le_of_gt hv) hh

/-- Every asymptotically optimal convex family eventually has an actual
attaining outward apex direction in the original body's closure. -/
theorem asymptotic_optimal_eventual_outward
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀))) :
    ∀ᶠ i in l, ∃ e:E,‖e‖=1 ∧ (1+unitHausdorff (K i))•e∈closure (K i) := by
  filter_upwards [asymptotic_optimal_no_inward e₀ he₀ hd K hAdm hPos hH hRatio,hAdm,hPos] with i hno ha hp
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
  · exact hout
  · exact False.elim (hno hin)

/-- Sharp asymptotic profile rigidity in actual Haar L² for every sequence
(or general filter family) of attaining outward apex directions. In
particular the direction may vary arbitrarily with the body. -/
theorem asymptotic_optimal_outward_axis_L2
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>axisTopResidual (closure (K i)) (e i) (he i) (unitHausdorff (K i)))
      l (𝓝 0) := by
  let k := unitVarianceConversionFactor E
  let D := outwardSharpMomentCoefficient e₀
  let C := sharpUnitCoefficient e₀
  let E₀ := outwardMomentErrorCoefficient e₀
  let H := fun i=>unitHausdorff (K i)
  let R := fun i=>axisTopResidual (closure (K i)) (e i) (he i) (H i)
  have hk : 0<k := unitVarianceConversionFactor_pos e₀ he₀ hd
  have hC : C=k*D := rfl
  have hD : 0<D := by
    have hP := sharp_unit_coefficient_positive e₀ he₀ hd
    change 0<k*D at hP
    exact pos_of_mul_pos_right hP hk.le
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
  have hI := uniform_outward_variance_residual_lower e₀ he₀ hd hγ hγk
  have hE : Tendsto (fun i=>H i*E₀) l (𝓝 0) := by
    have H' := hH.mul_const E₀
    simpa using H'
  have hEsmall := hE.eventually (Iio_mem_nhds (show 0<ε/4 by positivity))
  have hClose := hRatio.eventually (Iio_mem_nhds (show C<C+k*ε/4 by
    have hh : 0<k*ε/4 := by positivity
    linarith))
  filter_upwards [hH'.eventually hI,hAdm,hApex,hEsmall,hClose] with i hi ha hap hEs hv
  have hlow := hi (K i) ha rfl (e i) (he i) hap
  change (k-γ)*(D-H i*E₀+R i)≤unitVarianceRatio (K i) at hlow
  have hR0 : 0≤R i := axisTopResidual_nonneg _ _ _ _
  have hRε : R i<ε := by
    by_contra! hn
    have hbase : D+3*ε/4≤D-H i*E₀+R i := by linarith
    have hmul := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hγk)
    have hγsmall : γ*(D+3*ε/4)≤k*ε/4 := by nlinarith [mul_nonneg hγ.le hε.le]
    have hc' : C+k*ε/2≤(k-γ)*(D+3*ε/4) := by rw [hC]; nlinarith only [hγsmall]
    have hf := hc'.trans (hmul.trans hlow)
    nlinarith only [hf,hv,mul_pos hk hε]
  change dist (R i) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hR0]
  exact hRε

/-- An actual choice of outward axes exists for any asymptotically optimal
family, and its normalized upper profile converges to the calibrated cone
in true Haar L² after centering on the attaining axis. -/
theorem asymptotic_optimal_profile_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) ∧
      Tendsto (fun i=>axisTopResidual (closure (K i)) (e i) (he i) (unitHausdorff (K i))) l (𝓝 0) := by
  classical
  let P := fun i:ι=>∃ e:E,‖e‖=1 ∧ (1+unitHausdorff (K i))•e∈closure (K i)
  let e := fun i:ι=>if hi:P i then Classical.choose hi else e₀
  have he : ∀ i,‖e i‖=1 := by
    intro i
    unfold e
    split
    · rename_i h
      exact (Classical.choose_spec h).1
    · exact he₀
  have hApex : ∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i) := by
    filter_upwards [asymptotic_optimal_eventual_outward e₀ he₀ hd K hAdm hPos hH hRatio] with i hi
    have hP : P i := hi
    unfold e
    rw [dif_pos hP]
    exact (Classical.choose_spec hP).2
  exact ⟨e,he,hApex,asymptotic_optimal_outward_axis_L2 e₀ he₀ hd K hAdm hPos hH hRatio e he hApex⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_no_inward
#print axioms SharpMomentGeometry.asymptotic_optimal_eventual_outward
#print axioms SharpMomentGeometry.asymptotic_optimal_outward_axis_L2
#print axioms SharpMomentGeometry.asymptotic_optimal_profile_rigidity
