/- SPDX-License-Identifier: MIT -/
import ExplicitDistanceKernelRemainder
import SharpBallPotentialDerivative
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform volume of a small ambient ball under unit-ball probability
is at most q^d, in positive dimension and for q≤1. -/
theorem unitBallProb_real_closedBall_le_pow
    (e:E) {q:ℝ} (hq:0≤q) :
    (unitBallProb:Measure E).real (closedBall e q)≤q^Module.finrank ℝ E := by
  let B := closedBall (0:E) 1
  let V := (volume:Measure E).real B
  have hVpos : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hEq : (unitBallProb:Measure E).real (closedBall e q)=
      (volume:Measure E).real (closedBall e q∩B)/V := by
    unfold Measure.real unitBallProb V B
    rw [Measure.smul_apply,Measure.restrict_apply measurableSet_closedBall,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_inv]
    simp only [measureReal_def,div_eq_mul_inv]
    ring
  rw [hEq]
  have hsub : closedBall e q∩B⊆closedBall e q := inter_subset_left
  have hM := measureReal_mono (μ:=volume) hsub measure_closedBall_lt_top.ne
  have hC : (volume:Measure E).real (closedBall e q)=q^Module.finrank ℝ E*V :=
    Measure.addHaar_real_closedBall' volume e hq
  rw [hC] at hM
  exact (div_le_iff₀ hVpos).2 hM

end ConvexDistancePolar
#print axioms ConvexDistancePolar.unitBallProb_real_closedBall_le_pow
