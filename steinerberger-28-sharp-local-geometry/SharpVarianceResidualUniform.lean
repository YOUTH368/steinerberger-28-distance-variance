/- SPDX-License-Identifier: MIT -/
import OutwardAmbientResidual
import SharpCanonicalPositiveVolume
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def unitVarianceConversionFactor (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  let d : ℝ := Module.finrank ℝ E
  let M := VarianceCut.innerSpaceMean (unitBallProb:Measure E) unitBallProb
  2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))

theorem unitVarianceConversionFactor_pos (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) : 0<unitVarianceConversionFactor E := by
  obtain ⟨_,_,hk⟩ := actual_variance_conversion_factor_exact_positive hd e he
  exact hk

/-- Uniform actual variance residual estimate, valid over all admissible
convex competitors and any actual attaining outward apex direction,
including nonclosed original K (its genuine closure is used). -/
theorem uniform_outward_variance_residual_lower
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (hγk:γ≤unitVarianceConversionFactor E) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E,unitAdmissible K → unitHausdorff K=h →
      ∀ e:E, ∀ he:‖e‖=1, (1+h)•e∈closure K →
        (unitVarianceConversionFactor E-γ)*
          (outwardSharpMomentCoefficient e₀-h*outwardMomentErrorCoefficient e₀+
            axisTopResidual (closure K) e he h)≤unitVarianceRatio K := by
  let k := unitVarianceConversionFactor E
  let B := closedBall (0:E) 1
  let d : ℝ := Module.finrank ℝ E
  obtain ⟨δ,hδ,hLocal⟩ := actual_convex_variance_local_explicitLeadingFactor hd e₀ he₀ hγ
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
  have hl : ∀ᶠ h:ℝ in 𝓝[>] 0,h<δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ h:ℝ in 𝓝[>] 0,h<(1:ℝ)/64 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/64)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hl,hs] with h hh hδ' hsmall
  intro K hK hH e he hapex
  rcases hK with ⟨hcv,hV,hcenter⟩
  let L := closure K
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure K hcv
  have hVL : (volume:Measure E) B=(volume:Measure E) L := hV.trans hVol.symm
  have hL0 : (volume:Measure E) L≠0 := hVL.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hLt : (volume:Measure E) L≠∞ := hVL.symm.trans_ne measure_closedBall_lt_top.ne
  have hbL := convex_isBounded_of_positive_finite_volume L isClosed_closure.measurableSet hcv.closure hL0 hLt
  have hcL : IsCompact L := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbL⟩
  have hneL : L.Nonempty := by
    by_contra hn
    exact hL0 (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have hc0 : (∫ x:E,x ∂normalizedVolume L)=0 := by rw [hLaw,hcenter]
  have hHL : hausdorffDist L B=h := hH
  have ha := compact_convex_hausdorff_annulus_dichotomy L hcL hcv.closure hneL
    (hHL ▸ hh)
  dsimp only at ha
  rw [hHL] at ha
  have hM := actual_outward_sharp_moment_residual_lower L hcL hcv.closure hd hVL e he hh hsmall.le ha.1 ha.2.1 hapex
  rw [outward_coefficient_direction_independent e e₀ he he₀,
    outward_error_direction_independent e e₀ he he₀] at hM
  have hLocal' := hLocal L isClosed_closure hcv.closure hbL hVL.symm hc0 (hHL ▸ hδ')
  let G := (∫ x:E,‖x‖^2 ∂normalizedVolume L)-(∫ x:E,‖x‖^2 ∂normalizedVolume B)
  let P := h^((d+3)/2)
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  change outwardSharpMomentCoefficient e₀-h*outwardMomentErrorCoefficient e₀+
    axisTopResidual L e he h≤G/P at hM
  change 0≤G ∧ (k-γ)*G≤VarianceCut.pairDistanceVariance (normalizedVolume L)-
    VarianceCut.pairDistanceVariance (unitBallProb:Measure E) at hLocal'
  change (k-γ)*(outwardSharpMomentCoefficient e₀-h*outwardMomentErrorCoefficient e₀+
    axisTopResidual L e he h)≤unitVarianceRatio K
  have hkγ : 0≤k-γ := sub_nonneg.mpr hγk
  calc
    _ ≤ (k-γ)*(G/P) := mul_le_mul_of_nonneg_left hM hkγ
    _ = ((k-γ)*G)/P := by ring
    _ ≤ _ := by
      unfold unitVarianceRatio
      rw [hH,←hLaw]
      exact div_le_div_of_nonneg_right hLocal'.2 hP.le

/-- Actual inward supporting-plane branch is separated from the sharp
variance coefficient by a strictly positive fixed gap, uniformly in
all bodies and all inward directions. -/
theorem uniform_inward_variance_strict_gap
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E) :
    ∃ η:ℝ,0<η ∧ ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E,unitAdmissible K →
      unitHausdorff K=h →
      (∃ e:E, ‖e‖=1 ∧ ∀ x∈closure K,⟪e,x⟫_ℝ≤1-h) →
      sharpUnitCoefficient e₀+η≤unitVarianceRatio K := by
  let k := unitVarianceConversionFactor E
  let D := outwardSharpMomentCoefficient e₀
  let C := capCoefficient e₀
  let g := C-D
  have hk : 0<k := unitVarianceConversionFactor_pos e₀ he₀ hd
  have hC : 0<C := by
    unfold C
    rw [capCoefficient_explicit]
    unfold transverseVolumeRatio
    have hW : 0<(volume:Measure (ℝ∙e₀)ᗮ).real (closedBall 0 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
    have hB : 0<(volume:Measure E).real (closedBall (0:E) 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
    positivity
  have hD : 0<D := by
    have hP := sharp_unit_coefficient_positive e₀ he₀ hd
    change 0<k*D at hP
    exact pos_of_mul_pos_right hP hk.le
  have hgap := actual_inward_coefficient_gap e₀ hd
  rw [←outward_coefficient_agrees e₀ hd] at hgap
  change D<3/4*C at hgap
  have hg : 0<g := by unfold g; linarith
  let ε := g/4
  let γ := k*g/(4*(C+1))
  let η := k*g/4
  have hε : 0<ε := by unfold ε; positivity
  have hγ : 0<γ := by unfold γ; positivity
  have hη : 0<η := by unfold η; positivity
  have hγk : γ≤k := by
    unfold γ
    apply (div_le_iff₀ (by positivity : (0:ℝ)<4*(C+1))).2
    have hgc : g≤C := by unfold g; linarith
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hgc)]
  have hγC : γ*C≤k*g/4 := by
    have hh : γ*(4*(C+1))=k*g := by unfold γ; field_simp
    nlinarith only [hh,hγ.le]
  have hLoss : k*D+η≤(k-γ)*(C-ε) := by
    unfold η ε
    have hCg : C=D+g := by unfold g; ring
    have hεγ := mul_nonneg hγ.le hg.le
    nlinarith only [hγC,hεγ,mul_pos hk hg,hCg]
  refine ⟨η,hη,?_⟩
  obtain ⟨δ,hδ,hLocal⟩ := actual_convex_variance_local_explicitLeadingFactor hd e₀ he₀ hγ
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
  have hl : ∀ᶠ h:ℝ in 𝓝[>] 0,h<δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [inward_branch_uniform_lower e₀ he₀ hd hε,hp,hl] with h hCap hh hδ'
  rintro K ⟨hcv,hV,hcenter⟩ hH ⟨e,he,hIn⟩
  let B := closedBall (0:E) 1
  let L := closure K
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure K hcv
  have hVL : (volume:Measure E) B=(volume:Measure E) L := hV.trans hVol.symm
  have hL0 : (volume:Measure E) L≠0 := hVL.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hLt : (volume:Measure E) L≠∞ := hVL.symm.trans_ne measure_closedBall_lt_top.ne
  have hbL := convex_isBounded_of_positive_finite_volume L isClosed_closure.measurableSet hcv.closure hL0 hLt
  have hc0 : (∫ x:E,x ∂normalizedVolume L)=0 := by rw [hLaw,hcenter]
  have hHL : hausdorffDist L B=h := hH
  have hMom := hCap e he L hcv.closure hVL hIn
  have hLoc := hLocal L isClosed_closure hcv.closure hbL hVL.symm hc0 (hHL ▸ hδ')
  let G := (∫ x:E,‖x‖^2 ∂normalizedVolume L)-(∫ x:E,‖x‖^2 ∂normalizedVolume B)
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  change (C-ε)*P≤G at hMom
  have hMom' : C-ε≤G/P := (le_div_iff₀ hP).2 hMom
  change 0≤G ∧ (k-γ)*G≤VarianceCut.pairDistanceVariance (normalizedVolume L)-
    VarianceCut.pairDistanceVariance (unitBallProb:Measure E) at hLoc
  change k*D+η≤unitVarianceRatio K
  calc
    _ ≤ (k-γ)*(C-ε) := hLoss
    _ ≤ (k-γ)*(G/P) := mul_le_mul_of_nonneg_left hMom' (sub_nonneg.mpr hγk)
    _ = ((k-γ)*G)/P := by ring
    _ ≤ _ := by
      unfold unitVarianceRatio
      rw [hH,←hLaw]
      exact div_le_div_of_nonneg_right hLoc.2 hP.le

end SharpMomentGeometry
#print axioms SharpMomentGeometry.unitVarianceConversionFactor_pos
#print axioms SharpMomentGeometry.uniform_outward_variance_residual_lower
#print axioms SharpMomentGeometry.uniform_inward_variance_strict_gap
