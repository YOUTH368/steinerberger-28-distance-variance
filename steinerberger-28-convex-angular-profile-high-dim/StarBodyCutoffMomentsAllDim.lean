/- SPDX-License-Identifier: MIT -/
import ConvexGeometryCore
import ConvexTwoShellProfileIndependent
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual Haar unit-ball probability cut off at an arbitrary measurable
angular radius between zero and one. -/
theorem unitBall_cutoff_lintegral_allDim
    (hd : 0 < Module.finrank ℝ E)
    (ρ : E → ℝ) (hρ : Measurable ρ) (hb : ∀ u, ρ u ∈ Icc 0 1)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    let η := (unitBallProb : Measure E)
    let σ := η.map rayDirection
    let ν := η.map (fun x : E => ‖x‖)
    let S := {x : E | ‖x‖ ≤ ρ (rayDirection x)}
    (∫⁻ x in S, g ‖x‖ ∂η) =
      ∫⁻ u, ∫⁻ t, g (ρ u*t) ∂ν ∂(σ.withDensity (fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E))) := by
  dsimp only
  let η := (unitBallProb : Measure E)
  let c := ((volume : Measure E) (closedBall (0:E) 1))⁻¹
  let σ := η.map rayDirection
  let ν := η.map (fun x : E => ‖x‖)
  let D : Set (E × ℝ) := {z | z.2 ≤ ρ z.1}
  let f : E → E × ℝ := fun x => (rayDirection x, ‖x‖)
  have hη : η = (c • (volume : Measure E)).restrict (closedBall (0:E) 1) := by
    simp only [η,c,unitBallProb,Measure.restrict_smul]
  have h0 := unitBallProb_zero_singleton (E:=E) (by omega : 0 < Module.finrank ℝ E)
  have hD : MeasurableSet D := measurableSet_le measurable_snd (hρ.comp measurable_fst)
  have hf : Measurable f := measurable_rayDirection.prodMk continuous_norm.measurable
  have hj : η.map f = σ.prod ν := unitBall_direction_radius_map_prod c η hη h0
  calc
    _ = ∫⁻ x, (g ∘ Prod.snd) (f x) ∂(η.restrict (f ⁻¹' D)) := rfl
    _ = ∫⁻ z, (g ∘ Prod.snd) z ∂((η.restrict (f ⁻¹' D)).map f) :=
      (lintegral_map (hg.comp measurable_snd) hf).symm
    _ = ∫⁻ z in D, g z.2 ∂(σ.prod ν) := by
      rw [← Measure.restrict_map hf hD, hj]
      rfl
    _ = _ := lintegral_radial_cutoff_scale_mixture _ _ _ hρ _
      ((hρ.pow_const (Module.finrank ℝ E)).ennreal_ofReal)
      (fun u => by
        exact unitBall_radius_truncation_smul c η hη h0
          (by omega : 0 < Module.finrank ℝ E) (ρ u) (hb u).1 (hb u).2) g hg

/-- Angular volume coordinate and actual cutoff mass, in every positive dimension. -/
theorem unitBall_cutoff_mass_allDim
    (hd : 0 < Module.finrank ℝ E)
    (ρ : E → ℝ) (hρ : Measurable ρ) (hb : ∀ u, ρ u ∈ Icc 0 1) :
    let η := (unitBallProb : Measure E)
    let σ := η.map rayDirection
    let S := {x : E | ‖x‖ ≤ ρ (rayDirection x)}
    η.real S = ∫ u, ρ u^(Module.finrank ℝ E) ∂σ := by
  dsimp only
  let η := (unitBallProb : Measure E)
  let σ := η.map rayDirection
  let ν := η.map (fun x : E => ‖x‖)
  let S := {x : E | ‖x‖ ≤ ρ (rayDirection x)}
  let _ : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map measurable_rayDirection.aemeasurable
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map continuous_norm.measurable.aemeasurable
  have hρ2I : Integrable (fun u => ρ u^(Module.finrank ℝ E)) σ := by
    apply Integrable.of_bound (hρ.pow_const _).aestronglyMeasurable 1
    filter_upwards [] with u
    rw [Real.norm_of_nonneg (pow_nonneg (hb u).1 _)]
    exact pow_le_one₀ (hb u).1 (hb u).2
  have h := unitBall_cutoff_lintegral_allDim hd ρ hρ hb (fun _ => 1) measurable_const
  change (∫⁻ x in S, (1:ℝ≥0∞) ∂η) =
    ∫⁻ u, ∫⁻ _ : ℝ, (1:ℝ≥0∞) ∂ν ∂(σ.withDensity (fun u => ENNReal.ofReal (ρ u^(Module.finrank ℝ E)))) at h
  have hA : η S = ∫⁻ _ : E, (1:ℝ≥0∞) ∂(σ.withDensity (fun u => ENNReal.ofReal (ρ u^(Module.finrank ℝ E)))) := by
    calc
      _ = ∫⁻ x in S, (1:ℝ≥0∞) ∂η := by simp
      _ = _ := by simpa only [lintegral_const, one_mul, measure_univ] using h
  rw [lintegral_withDensity_eq_lintegral_mul _ ((hρ.pow_const (Module.finrank ℝ E)).ennreal_ofReal) measurable_const] at hA
  change η S = ∫⁻ u, ENNReal.ofReal (ρ u^(Module.finrank ℝ E)) * 1 ∂σ at hA
  simp only [mul_one] at hA
  rw [← ofReal_integral_eq_lintegral_ofReal hρ2I
    (Filter.Eventually.of_forall fun u => pow_nonneg (hb u).1 _)] at hA
  change (η S).toReal = _
  rw [hA, ENNReal.toReal_ofReal (integral_nonneg fun u => pow_nonneg (hb u).1 _)]

/-- Angular (d+2)-moment determines the actual unnormalized cutoff
second moment in the unit ball. -/
theorem unitBall_cutoff_secondMoment_allDim
    (hd : 0 < Module.finrank ℝ E)
    (ρ : E → ℝ) (hρ : Measurable ρ) (hb : ∀ u, ρ u ∈ Icc 0 1) :
    let η := (unitBallProb : Measure E)
    let σ := η.map rayDirection
    let S := {x : E | ‖x‖ ≤ ρ (rayDirection x)}
    (∫ x in S, ‖x‖^2 ∂η) = ((Module.finrank ℝ E:ℝ)/((Module.finrank ℝ E:ℝ)+2)) * ∫ u, ρ u^(Module.finrank ℝ E+2) ∂σ := by
  dsimp only
  let η := (unitBallProb : Measure E)
  let σ := η.map rayDirection
  let ν := η.map (fun x : E => ‖x‖)
  let S := {x : E | ‖x‖ ≤ ρ (rayDirection x)}
  let w := fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E)
  let g := fun t : ℝ => ENNReal.ofReal (t^2)
  let _ : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map measurable_rayDirection.aemeasurable
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map continuous_norm.measurable.aemeasurable
  have hg : Measurable g := (measurable_id.pow_const 2).ennreal_ofReal
  have hρ4I : Integrable (fun u => ρ u^(Module.finrank ℝ E+2)) σ := by
    apply Integrable.of_bound (hρ.pow_const _).aestronglyMeasurable 1
    filter_upwards [] with u
    rw [Real.norm_of_nonneg (pow_nonneg (hb u).1 _)]
    exact pow_le_one₀ (hb u).1 (hb u).2
  have hνm : (∫⁻ t, g t ∂ν) = ENNReal.ofReal ((Module.finrank ℝ E:ℝ)/((Module.finrank ℝ E:ℝ)+2)) := by
    rw [lintegral_map hg continuous_norm.measurable]
    change (∫⁻ x : E, ENNReal.ofReal (‖x‖^2) ∂η) = _
    rw [← ofReal_integral_eq_lintegral_ofReal unitBallProb_second_moment_finite
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    have hh := ConvexDistancePolarProfileRaw.haarUniform_closedBall_dist_sq
      (0:E) 1 zero_lt_one (show 0 < Module.finrank ℝ E by omega)
    change (∫ x : E, dist x 0 ^ 2 ∂η) = _ at hh
    norm_num [dist_zero_right] at hh
    exact hh
  have h := unitBall_cutoff_lintegral_allDim hd ρ hρ hb g hg
  change (∫⁻ x in S, ENNReal.ofReal (‖x‖^2) ∂η) =
    ∫⁻ u, ∫⁻ t, g (ρ u*t) ∂ν ∂(σ.withDensity w) at h
  have hi (u : E) : (∫⁻ t, g (ρ u*t) ∂ν) =
      ENNReal.ofReal (ρ u^2) * ENNReal.ofReal ((Module.finrank ℝ E:ℝ)/((Module.finrank ℝ E:ℝ)+2)) := by
    have he : (fun t => g (ρ u*t)) = fun t => ENNReal.ofReal (ρ u^2)*g t := by
      funext t
      unfold g
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [he, lintegral_const_mul _ hg, hνm]
  simp_rw [hi] at h
  have hw : Measurable w := (hρ.pow_const _).ennreal_ofReal
  change (∫⁻ x in S, ENNReal.ofReal (‖x‖^2) ∂η) =
    ∫⁻ u, ((fun u => ENNReal.ofReal (ρ u^2)) * (fun _ : E => ENNReal.ofReal ((Module.finrank ℝ E:ℝ)/((Module.finrank ℝ E:ℝ)+2)))) u ∂σ.withDensity w at h
  rw [lintegral_withDensity_eq_lintegral_mul _ hw (((hρ.pow_const 2).ennreal_ofReal).mul measurable_const)] at h
  change (∫⁻ x in S, ENNReal.ofReal (‖x‖^2) ∂η) =
    ∫⁻ u, w u * (ENNReal.ofReal (ρ u^2)*ENNReal.ofReal ((Module.finrank ℝ E:ℝ)/((Module.finrank ℝ E:ℝ)+2))) ∂σ at h
  have he : (fun u => w u * (ENNReal.ofReal (ρ u^2)*ENNReal.ofReal ((Module.finrank ℝ E:ℝ)/((Module.finrank ℝ E:ℝ)+2)))) =
      fun u => ENNReal.ofReal (ρ u^(Module.finrank ℝ E+2))*ENNReal.ofReal ((Module.finrank ℝ E:ℝ)/((Module.finrank ℝ E:ℝ)+2)) := by
    funext u
    unfold w
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (hb u).1 _)]
    congr 2
    rw [pow_add]
  rw [he, lintegral_mul_const _ (hρ.pow_const (Module.finrank ℝ E+2)).ennreal_ofReal] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hρ4I
    (Filter.Eventually.of_forall fun u => pow_nonneg (hb u).1 _)] at h
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((continuous_norm.pow 2).aestronglyMeasurable), h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg fun u => pow_nonneg (hb u).1 _),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((Module.finrank ℝ E:ℝ)/((Module.finrank ℝ E:ℝ)+2)))]
  ring

#print axioms unitBall_cutoff_lintegral_allDim
#print axioms unitBall_cutoff_mass_allDim
#print axioms unitBall_cutoff_secondMoment_allDim
end ConvexDistancePolar
