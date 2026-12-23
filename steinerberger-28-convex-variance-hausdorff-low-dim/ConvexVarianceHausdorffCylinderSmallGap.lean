/- SPDX-License-Identifier: MIT -/
import ConvexVarianceHausdorffCylinderCriterion
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A strict small variance excess is sufficient to activate the local
Hausdorff bound, without separately testing missing-volume deficit. -/
theorem convex_variance_smallGap_hausdorff_cylinder_of_unitBallMoment
    (hd : 2 ≤ Module.finrank ℝ E) (hAnalytic : UnitBallMomentVarianceComparison E)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let d : ℝ := Module.finrank ℝ E
      let C := 4*(d+2)/d^2
      let H := Metric.hausdorffDist (closure K) B
      let VB := pairDistanceVariance (normalizedVolume B)
      let VK := pairDistanceVariance (normalizedVolume K)
      (volume : Measure E) B = (volume : Measure E) K ∧
        (VK-VB < VB*C*((1:ℝ)/64)^(Module.finrank ℝ E+1) →
          VB*C*(H/(32*r))^(Module.finrank ℝ E+1) ≤ VK-VB) := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  obtain ⟨r,hr,hV,hδlt,hgap,hlocal⟩ :=
    convex_variance_hausdorff_cylinder_of_unitBallMoment hd hAnalytic K hConv hvol hfin
  let B := closedBall a r
  let δ := (volume : Measure E).real (B\K)/(volume : Measure E).real B
  let d : ℝ := Module.finrank ℝ E
  let C := 4*(d+2)/d^2
  let τ := ((1:ℝ)/64)^(Module.finrank ℝ E+1)
  let H := Metric.hausdorffDist (closure K) B
  let VB := pairDistanceVariance (normalizedVolume B)
  let VK := pairDistanceVariance (normalizedVolume K)
  change VB*angularPowerProfile (1+2/d) δ ≤ VK-VB at hgap
  change δ^2<τ → VB*(C*(H/(32*r))^(Module.finrank ℝ E+1)) ≤ VK-VB at hlocal
  refine ⟨r,hr,hV,?_⟩
  intro hsmall
  change VK-VB < VB*C*τ at hsmall
  have hVB : 0≤VB := haarPairDistanceVariance_closedBall_nonneg a r hr
  have hdR : 0<d := by
    change 0<(Module.finrank ℝ E:ℝ)
    exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hC : 0<C := by unfold C; positivity
  have hcoef : 2*(1+2/d)*((1+2/d)-1)=C := by unfold C; field_simp [hdR.ne']; ring
  have hh := le_max_left (2*(1+2/d)*((1+2/d)-1)*δ^2)
    (if 1≤(1+2/d)*δ then (1-δ)^(1-(1+2/d))-1 else 0)
  have hQ := (mul_le_mul_of_nonneg_left hh hVB).trans hgap
  rw [hcoef,←mul_assoc] at hQ
  have hprod : 0<VB*C := by
    by_contra! hn
    have hzero := le_antisymm hn (mul_nonneg hVB hC.le)
    rw [hzero,zero_mul] at hQ hsmall
    linarith only [hQ,hsmall]
  have hδsq := (mul_lt_mul_iff_right₀ hprod).mp (hQ.trans_lt hsmall)
  change VB*C*(H/(32*r))^(Module.finrank ℝ E+1) ≤ VK-VB
  rw [mul_assoc]
  exact hlocal hδsq
#print axioms convex_variance_smallGap_hausdorff_cylinder_of_unitBallMoment
end ConvexDistancePolar
