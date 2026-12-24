/- SPDX-License-Identifier: MIT -/
import SharpBoundaryMeanRadial
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For two independent true uniform unit-ball points, equality of their
radii is a product-measure-null event. -/
theorem actual_unitBall_radius_tie_null (hd : 0<Module.finrank ℝ E) :
    ∀ᵐ p : E×E ∂(unitBallProb : Measure E).prod unitBallProb, ‖p.1‖≠‖p.2‖ := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  let β := (unitBallProb : Measure E)
  have hmeas : MeasurableSet {p : E×E | ‖p.1‖≠‖p.2‖} :=
    (measurableSet_eq_fun (continuous_norm.comp continuous_fst).measurable
      (continuous_norm.comp continuous_snd).measurable).compl
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  refine Eventually.of_forall fun x => ?_
  change ∀ᵐ y : E ∂β, ‖x‖≠‖y‖
  rw [ae_iff]
  have hs : {y : E | ¬‖x‖≠‖y‖}=sphere (0:E) ‖x‖ := by
    ext y
    simp only [Set.mem_ofPred_eq,not_not,mem_sphere,dist_zero_right,eq_comm]
  rw [hs]
  change (unitBallProb : Measure E) (sphere (0:E) ‖x‖)=0
  rw [unitBallProb,Measure.smul_apply,Measure.restrict_apply isClosed_sphere.measurableSet,smul_eq_mul]
  have hh : (volume : Measure E) (sphere (0:E) ‖x‖ ∩ closedBall 0 1)=0 :=
    measure_mono_null inter_subset_left (Measure.addHaar_sphere (volume : Measure E) 0 ‖x‖)
  rw [hh,mul_zero]

/-- Partitioning the actual pair domain by larger radius, then rescaling
the subordinate-radius integration, evaluates the true mean in terms of
the boundary potential. -/
theorem actual_unitBall_mean_eq_boundaryPotential
    (hd : 0<Module.finrank ℝ E) (e : E) (he : ‖e‖=1) :
    let d : ℝ := Module.finrank ℝ E
    let β := (unitBallProb : Measure E)
    VarianceCut.innerSpaceMean β β =
      (2*d/(2*d+1))*VarianceCut.distancePotential β e := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let D := Module.finrank ℝ E
  let β := (unitBallProb : Measure E)
  let μ := β.prod β
  let B := closedBall (0:E) 1
  let P := VarianceCut.distancePotential β
  let F := fun p : E×E => ‖p.1-p.2‖
  let S := {p : E×E | ‖p.2‖≤‖p.1‖}
  let T := {p : E×E | ‖p.1‖≤‖p.2‖}
  have hdR : 0<d := by
    change 0<(Module.finrank ℝ E:ℝ);exact_mod_cast hd
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hβeq : normalizedVolume B=β := rfl
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBvol : (volume : Measure E) B≠0 :=
    (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne'
  have hβ₁ : Integrable (fun x : E=>‖x‖) β := by
    rw [← hβeq]; exact (normalizedVolume_bounded_norm_moments B hB isBounded_closedBall hBvol).1
  have hF : Integrable F μ :=
    ((hβ₁.comp_fst β).add (hβ₁.comp_snd β)).mono' (by unfold F;fun_prop)
      (Eventually.of_forall fun p => by
        change ‖‖p.1-p.2‖‖≤‖p.1‖+‖p.2‖
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
  have hS : MeasurableSet S := measurableSet_le (continuous_norm.comp continuous_snd).measurable
    (continuous_norm.comp continuous_fst).measurable
  have hT : MeasurableSet T := measurableSet_le (continuous_norm.comp continuous_fst).measurable
    (continuous_norm.comp continuous_snd).measurable
  have hTie := actual_unitBall_radius_tie_null (E:=E) hd
  change ∀ᵐ p : E×E ∂μ, ‖p.1‖≠‖p.2‖ at hTie
  have hAE : F =ᵐ[μ] (fun p => S.indicator F p+T.indicator F p) := by
    filter_upwards [hTie] with p hp
    by_cases hlt : ‖p.2‖<‖p.1‖
    · have hs : p∈S := hlt.le
      have ht : p∉T := not_le_of_gt hlt
      rw [indicator_of_mem hs,indicator_of_notMem ht,add_zero]
    · have hlt' : ‖p.1‖<‖p.2‖ := lt_of_le_of_ne (le_of_not_gt hlt) hp
      have hs : p∉S := not_le_of_gt hlt'
      have ht : p∈T := hlt'.le
      rw [indicator_of_notMem hs,indicator_of_mem ht,zero_add]
  have hFS := hF.indicator hS
  have hFT := hF.indicator hT
  have hSplit : (∫ p,F p ∂μ)=(∫ p,S.indicator F p ∂μ)+(∫ p,T.indicator F p ∂μ) := by
    calc
      _ = ∫ p,S.indicator F p+T.indicator F p ∂μ := integral_congr_ae hAE
      _ = _ := integral_add hFS hFT
  have hSwapFun (p : E×E) : S.indicator F p.swap=T.indicator F p := by
    by_cases hp : p∈T
    · have hp' : p.swap∈S := hp
      rw [indicator_of_mem hp',indicator_of_mem hp]
      exact norm_sub_rev _ _
    · have hp' : p.swap∉S := hp
      rw [indicator_of_notMem hp',indicator_of_notMem hp]
  have hSwap := integral_prod_swap (μ:=β) (ν:=β) (S.indicator F)
  simp_rw [hSwapFun] at hSwap
  change (∫ p,T.indicator F p ∂μ)=(∫ p,S.indicator F p ∂μ) at hSwap
  rw [hSwap] at hSplit
  have hInside : (∫ p,S.indicator F p ∂μ) =
      ∫ x : E, ‖x‖^(D+1)*P e ∂β := by
    rw [integral_prod _ hFS]
    apply integral_congr_ae
    have hmem : ∀ᵐ x : E ∂β,x∈B :=
      normalizedVolume_ae_mem B hB
    filter_upwards [hmem] with x hx
    calc
      _ = ∫ y : E in closedBall (0:E) ‖x‖, ‖x-y‖ ∂β := by
        rw [← integral_indicator isClosed_closedBall.measurableSet]
        apply integral_congr_ae
        refine Eventually.of_forall fun y => ?_
        change S.indicator F (x,y)=(closedBall (0:E) ‖x‖).indicator (fun y=>‖x-y‖) y
        by_cases hy : y∈closedBall (0:E) ‖x‖
        · have hp : (x,y)∈S := by
            change ‖y‖≤‖x‖
            simpa only [dist_zero_right] using mem_closedBall.mp hy
          rw [indicator_of_mem hp,indicator_of_mem hy]
        · have hp : (x,y)∉S := by
            intro hh
            change ‖y‖≤‖x‖ at hh
            exact hy (mem_closedBall.mpr (by simpa only [dist_zero_right] using hh))
          rw [indicator_of_notMem hp,indicator_of_notMem hy]
      _ = _ := actual_subordinate_radius_potential hd e he x hx
  rw [hInside,integral_mul_const,actual_unitBall_radial_power_moment hd (D+1)] at hSplit
  change VarianceCut.innerSpaceMean β β = _
  change VarianceCut.innerSpaceMean β β = d/(d+(D+1:ℕ))*P e+d/(d+(D+1:ℕ))*P e at hSplit
  rw [hSplit]
  rw [Nat.cast_add,Nat.cast_one]
  change d/(d+(d+1))*P e+d/(d+(d+1))*P e = (2*d/(2*d+1))*P e
  field_simp
  ring

/-- Exact boundary derivative coefficient in terms of the actual uniform-ball
pair-distance mean. -/
theorem actual_boundary_derivative_eq_pairMean
    (hd : 2≤Module.finrank ℝ E) (e : E) (he : ‖e‖=1) :
    let d : ℝ := Module.finrank ℝ E
    let β := (unitBallProb : Measure E)
    (∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β) =
      ((d+1)*(2*d+1)/(4*d^2))*VarianceCut.innerSpaceMean β β := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let β := (unitBallProb : Measure E)
  let M := VarianceCut.innerSpaceMean β β
  let P := VarianceCut.distancePotential β
  have hdR : 0<d := by
    change 0<(Module.finrank ℝ E:ℝ)
    exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hMean := actual_unitBall_mean_eq_boundaryPotential (by omega : 0<Module.finrank ℝ E) e he
  change M=(2*d/(2*d+1))*P e at hMean
  have hD := actual_boundary_derivative_eq_boundaryPotential hd e he
  change (∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β) = ((d+1)/(2*d))*P e at hD
  change (∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β) = ((d+1)*(2*d+1)/(4*d^2))*M
  rw [hD,hMean]
  field_simp
  ring

#print axioms actual_unitBall_radius_tie_null
#print axioms actual_unitBall_mean_eq_boundaryPotential
#print axioms actual_boundary_derivative_eq_pairMean
end ConvexDistancePolar
