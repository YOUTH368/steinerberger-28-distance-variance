/- SPDX-License-Identifier: MIT -/
import SharpTangentBallMoment
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Reflect and translate the centered unit-ball probability into the
unit ball tangent to the origin at e−e. -/
theorem unitBallProb_map_boundary_sub (e : E) :
    (unitBallProb : Measure E).map (fun y : E => e-y) =
      normalizedVolume (closedBall e 1) := by
  let μ := (volume : Measure E)
  let B := closedBall (0:E) 1
  let T := closedBall e 1
  let f := fun y : E => e-y
  have hmp : MeasurePreserving f μ μ := by
    simpa only [f,Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left μ e).comp (Measure.measurePreserving_neg μ)
  have hf := hmp.measurable
  have hT : MeasurableSet T := isClosed_closedBall.measurableSet
  have hpre : f ⁻¹' T=B := by
    ext y
    change dist (e-y) e≤1 ↔ dist y 0≤1
    rw [dist_eq_norm,dist_zero_right,sub_sub_cancel_left,norm_neg]
  have hmass : μ T=μ B := by
    rw [← hpre, ← Measure.map_apply hf hT,hmp.map_eq]
  change (normalizedVolume B).map f=normalizedVolume T
  rw [normalizedVolume,normalizedVolume,Measure.map_smul,← hpre,← Measure.restrict_map hf hT,
    hmp.map_eq,hmass,hpre]

/-- Exact evaluation of the actual radial derivative integral in terms of
the actual boundary value of the uniform-ball distance potential. -/
theorem actual_boundary_derivative_eq_boundaryPotential
    (hd : 2≤Module.finrank ℝ E) (e : E) (he : ‖e‖=1) :
    let d : ℝ := Module.finrank ℝ E
    (∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb : Measure E)) =
      ((d+1)/(2*d))*VarianceCut.distancePotential (unitBallProb : Measure E) e := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let β := (unitBallProb : Measure E)
  let T := closedBall e 1
  let f := fun y : E => e-y
  have hf : Measurable f := by fun_prop
  have hmap : β.map f=normalizedVolume T := unitBallProb_map_boundary_sub e
  have hm : Measurable (fun x : E => ⟪x,e⟫/‖x‖) := by fun_prop
  have hI : (∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β) =
    ((volume : Measure E).real T)⁻¹*(∫ x : E in T, ⟪x,e⟫/‖x‖) := by
    calc
      _ = ∫ x : E, ⟪x,e⟫/‖x‖ ∂β.map f :=
        (integral_map hf.aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by rw [hmap,integral_normalizedVolume_real]
  have hP : VarianceCut.distancePotential β e =
    ((volume : Measure E).real T)⁻¹*(∫ x : E in T, ‖x‖) := by
    calc
      _ = ∫ x : E, ‖x‖ ∂β.map f :=
        (integral_map hf.aemeasurable continuous_norm.stronglyMeasurable.aestronglyMeasurable).symm
      _ = _ := by rw [hmap,integral_normalizedVolume_real]
  change (∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β) = ((d+1)/(2*d))*VarianceCut.distancePotential β e
  rw [hI,hP]
  have hh := tangentBall_direction_moment_identity hd e he
  change (∫ x : E in T,⟪x,e⟫/‖x‖)=((d+1)/(2*d))*(∫ x : E in T,‖x‖) at hh
  rw [hh]
  ring

#print axioms unitBallProb_map_boundary_sub
#print axioms actual_boundary_derivative_eq_boundaryPotential
end ConvexDistancePolar
