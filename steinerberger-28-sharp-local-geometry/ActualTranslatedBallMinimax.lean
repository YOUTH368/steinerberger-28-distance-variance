/- SPDX-License-Identifier: MIT -/
import ActualTranslatedHausdorffProfile
import TranslatedBallMinimaxCore
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The best fixed-radius translated unit ball has asymptotic scaled
Hausdorff error (1+D_d)/2. The infimum is over all centers. -/
theorem asymptotic_optimal_bestTranslatedUnitBall_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>bestTranslatedUnitBallHausdorff (closure (K i))/unitHausdorff (K i)) l
      (𝓝 ((1+dimensionNegativeDepth E)/2)) := by
  let D := dimensionNegativeDepth E
  let m := (1+D)/2
  have hD : 0≤D := (dimension_negative_depth_positive (E:=E) hd).le
  have hD1 : D≤1 := (dimension_negative_depth_lt_one (E:=E) hd).le
  have hm1 : m≤1 := by unfold m; linarith
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hprof := asymptotic_optimal_translatedUnitBall_profile e₀ he₀ hd K hAdm hPos hH hRatio e he hApex 2 (ε/2)
    (by norm_num) (by positivity)
  filter_upwards [hAdm,hPos,hApex,hprof] with i ha hp hap hP
  let C := closure (K i)
  let h := unitHausdorff (K i)
  obtain ⟨hc,_,_,_⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hne : C.Nonempty := ⟨_,hap⟩
  have hH0 : hausdorffDist C (closedBall (0:E) 1)=h := rfl
  have hLower : (m-ε/2)*h≤bestTranslatedUnitBallHausdorff C := by
    apply le_bestTranslatedUnitBallHausdorff
    intro x
    by_cases hx:‖x‖≤2*h
    · let z := h⁻¹•x
      have hz : ‖z‖≤2 := by
        unfold z
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),←div_eq_inv_mul]
        apply (div_le_iff₀ hp).2
        linarith
      have hzx : h•z=x := by unfold z; rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
      have hE := hP z hz
      change |hausdorffDist C (closedBall (h•z) 1)/h -
        max (max ‖z‖ (1-⟪e i,z⟫_ℝ)) (max ‖z‖ (D+⟪e i,z⟫_ℝ))|≤ε/2 at hE
      rw [hzx,abs_le] at hE
      have hMin := (translated_profile_minimum (e i) z (he i) hD hD1).1
      change m≤_ at hMin
      apply (le_div_iff₀ hp).mp
      linarith only [hE.1,hMin]
    · have hN := center_norm_le_sum_hausdorff C hc hne x
      rw [hH0] at hN
      have hh : h≤hausdorffDist C (closedBall x 1) := by linarith only [hN,lt_of_not_ge hx]
      exact (show (m-ε/2)*h≤h by
        have H := mul_le_mul_of_nonneg_right (show m-ε/2≤1 by linarith) hp.le
        simpa only [one_mul] using H).trans hh
  let z₀ := ((1-D)/2)•e i
  have hM := (translated_profile_minimum (e i) z₀ (he i) hD hD1).2
  change ‖z₀‖≤1 ∧ max (max ‖z₀‖ (1-⟪e i,z₀⟫_ℝ))
    (max ‖z₀‖ (D+⟪e i,z₀⟫_ℝ))=m at hM
  have hUpper : bestTranslatedUnitBallHausdorff C/h≤m+ε/2 := by
    have hE := hP z₀ (hM.1.trans (by norm_num))
    change |hausdorffDist C (closedBall (h•z₀) 1)/h -
      max (max ‖z₀‖ (1-⟪e i,z₀⟫_ℝ)) (max ‖z₀‖ (D+⟪e i,z₀⟫_ℝ))|≤ε/2 at hE
    rw [hM.2,abs_le] at hE
    have hU := div_le_div_of_nonneg_right (bestTranslatedUnitBallHausdorff_le C (h•z₀)) hp.le
    linarith only [hE.2,hU]
  have hLower' := (le_div_iff₀ hp).mpr hLower
  change dist (bestTranslatedUnitBallHausdorff C/h) m < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hLower',hUpper,hε]

/-- The explicit axial center achieves the limiting minimax value.
This does not assert uniqueness of optimal centers. -/
theorem asymptotic_optimal_axialTranslatedUnitBall_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>hausdorffDist (closure (K i))
      (closedBall (unitHausdorff (K i)•(((1-dimensionNegativeDepth E)/2)•e i)) 1)/
      unitHausdorff (K i)) l (𝓝 ((1+dimensionNegativeDepth E)/2)) := by
  let D := dimensionNegativeDepth E
  let m := (1+D)/2
  have hD : 0≤D := (dimension_negative_depth_positive (E:=E) hd).le
  have hD1 : D≤1 := (dimension_negative_depth_lt_one (E:=E) hd).le
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hprof := asymptotic_optimal_translatedUnitBall_profile e₀ he₀ hd K hAdm hPos hH hRatio e he hApex 1 (ε/2)
    (by norm_num) (by positivity)
  filter_upwards [hprof] with i hP
  let z₀ := ((1-D)/2)•e i
  have hM := (translated_profile_minimum (e i) z₀ (he i) hD hD1).2
  change ‖z₀‖≤1 ∧ max (max ‖z₀‖ (1-⟪e i,z₀⟫_ℝ))
    (max ‖z₀‖ (D+⟪e i,z₀⟫_ℝ))=m at hM
  have hE := hP z₀ hM.1
  change |hausdorffDist (closure (K i)) (closedBall (unitHausdorff (K i)•z₀) 1)/unitHausdorff (K i) -
    max (max ‖z₀‖ (1-⟪e i,z₀⟫_ℝ)) (max ‖z₀‖ (D+⟪e i,z₀⟫_ℝ))|≤ε/2 at hE
  rw [hM.2] at hE
  rw [Real.dist_eq]
  change |hausdorffDist (closure (K i)) (closedBall (unitHausdorff (K i)•z₀) 1)/unitHausdorff (K i)-m|<ε
  exact hE.trans_lt (by linarith)

/-- Exact symmetric fixed-radius minimax identity on every admissible
positive-height body, not merely its asymptotic limit. -/
theorem symmetric_unit_bestTranslatedUnitBall_ratio_eq_one
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    (hPos:0<unitHausdorff K) :
    bestTranslatedUnitBallHausdorff (closure K)/unitHausdorff K=1 := by
  obtain ⟨hc,hcv,_,_⟩ := unit_admissible_closure_annulus K hAdm hPos
  have hneK : K.Nonempty := by
    by_contra! hEmpty
    have hV := hAdm.2.1
    rw [hEmpty,measure_empty] at hV
    exact (measure_closedBall_pos (volume:Measure E) (0:E) (by norm_num : (0:ℝ)<1)).ne' hV
  have hne : (closure K).Nonempty := hneK.closure
  rw [symmetric_bestTranslatedUnitBallHausdorff_eq_centered (closure K) hc hcv hne
    (originSymmetric_closure K hSym)]
  change unitHausdorff K/unitHausdorff K=1
  exact div_self hPos.ne'

#print axioms asymptotic_optimal_bestTranslatedUnitBall_limit
#print axioms asymptotic_optimal_axialTranslatedUnitBall_limit
#print axioms symmetric_unit_bestTranslatedUnitBall_ratio_eq_one
end SharpMomentGeometry
