/- SPDX-License-Identifier: MIT -/
import SharpVariancePotentialExchange
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A pointwise radial derivative of the distance kernel at a nonsingular boundary point. -/
theorem distanceKernel_boundary_derivative (e y : E) (h : e≠y) :
    HasDerivAt (fun t : ℝ => ‖t • e-y‖) (⟪e-y,e⟫/‖e-y‖) 1 := by
  have h₀ : HasDerivAt (fun t : ℝ => t • e-y) e 1 := by
    simpa only [one_smul] using ((hasDerivAt_id' (1:ℝ)).smul_const e).sub_const y
  have hs := h₀.norm_sq
  simp only [one_smul] at hs
  have hp : 0<‖e-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : ‖(1:ℝ) • e-y‖^2 ≠ 0 := by
    simp only [one_smul]
    exact pow_ne_zero 2 hp.ne'
  have hS := hs.sqrt hsq
  simp only [one_smul,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at hS
  have heq : (2*⟪e-y,e⟫)/(2*‖e-y‖) = ⟪e-y,e⟫/‖e-y‖ := by
    field_simp
  rw [heq] at hS
  exact hS

/-- Differentiation of the true unit-ball distance potential under the
Haar integral at radius one. The derivative exists and is the stated
integral of the radial distance-kernel derivative. -/
theorem actual_unitBall_radial_hasDerivAt
    (hd : 2≤Module.finrank ℝ E) (e : E) (he : ‖e‖=1) :
    HasDerivAt (fun t : ℝ =>
      VarianceCut.distancePotential (unitBallProb : Measure E) (t • e))
      (∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb : Measure E)) 1 := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0<Module.finrank ℝ E)
  let β := (unitBallProb : Measure E)
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  let F (t : ℝ) (y : E) := ‖t • e-y‖
  let F' (y : E) := ⟪e-y,e⟫/‖e-y‖
  have hβeq : normalizedVolume (closedBall (0:E) 1)=β := rfl
  have hBvol : (volume : Measure E) (closedBall (0:E) 1)≠0 :=
    (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne'
  have hβ₁ : Integrable (fun x : E => ‖x‖) β := by
    rw [← hβeq]
    exact (normalizedVolume_bounded_norm_moments (closedBall (0:E) 1)
      isClosed_closedBall.measurableSet isBounded_closedBall hBvol).1
  have hFint : Integrable (F 1) β := by
    simpa only [F,one_smul] using VarianceCut.integrable_potential_slice β e hβ₁
  have hF'm : AEStronglyMeasurable F' β := by
    have hm : Measurable F' := by unfold F'; fun_prop
    exact hm.aestronglyMeasurable
  have hm : ∀ᶠ t : ℝ in 𝓝 1, AEStronglyMeasurable (F t) β :=
    Eventually.of_forall fun t => by unfold F; fun_prop
  have hLip : ∀ᵐ y : E ∂β, LipschitzOnWith (Real.nnabs (1:ℝ)) (fun t : ℝ => F t y) univ := by
    refine Eventually.of_forall fun y => ?_
    apply LipschitzOnWith.of_dist_le_mul
    intro t _ s _
    rw [Real.coe_nnabs,abs_one]
    change dist (‖t • e-y‖) (‖s • e-y‖) ≤ (1:ℝ)*dist t s
    calc
      _ ≤ dist (t • e-y) (s • e-y) := by simpa only [dist_eq_norm] using dist_norm_norm_le (t • e-y) (s • e-y)
      _ = _ := by
        rw [dist_sub_right,dist_eq_norm,← sub_smul,norm_smul,he,mul_one,
          Real.norm_eq_abs,Real.dist_eq,one_mul]
  have hsing : β ({e}:Set E)=0 := by
    unfold β unitBallProb
    rw [Measure.smul_apply,Measure.restrict_apply (measurableSet_singleton e)]
    have hh : (volume : Measure E) ({e}∩closedBall (0:E) 1)=0 :=
      measure_mono_null inter_subset_left (measure_singleton e)
    simp [hh]
  have hDiff : ∀ᵐ y : E ∂β, HasDerivAt (fun t : ℝ => F t y) (F' y) 1 := by
    have hne : ∀ᵐ y : E ∂β, y≠e := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using hsing
    filter_upwards [hne] with y hy
    exact distanceKernel_boundary_derivative e y hy.symm
  have h := hasDerivAt_integral_of_dominated_loc_of_lip (μ:=β)
    (F:=F) (F':=F') (x₀:=(1:ℝ)) (s:=univ) (bound:=fun _ : E => (1:ℝ))
    univ_mem hm hFint hF'm hLip (integrable_const _) hDiff
  exact h.2

/-- Nonnegativity of the actual boundary radial derivative integral. -/
theorem actual_unitBall_radial_derivative_nonneg (e : E) (he : ‖e‖=1) :
    0≤∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb : Measure E) := by
  let β := (unitBallProb : Measure E)
  have hmem : ∀ᵐ y : E ∂β, y∈closedBall (0:E) 1 :=
    normalizedVolume_ae_mem (closedBall (0:E) 1) isClosed_closedBall.measurableSet
  apply integral_nonneg_of_ae
  filter_upwards [hmem] with y hy
  have hn : ‖y‖≤1 := by simpa only [dist_zero_right] using mem_closedBall.mp hy
  have hi := real_inner_le_norm y e
  rw [he,mul_one] at hi
  apply div_nonneg _ (norm_nonneg _)
  rw [inner_sub_left,real_inner_self_eq_norm_sq,he,one_pow]
  linarith

#print axioms distanceKernel_boundary_derivative
#print axioms actual_unitBall_radial_hasDerivAt
#print axioms actual_unitBall_radial_derivative_nonneg
end ConvexDistancePolar
