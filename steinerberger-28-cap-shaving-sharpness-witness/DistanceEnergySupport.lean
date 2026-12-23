/- SPDX-License-Identifier: MIT -/
import ConvexGeometryCore
import EqualMassKernelEnergy
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ConvexDistancePolarSharp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def DPotential (μ : Measure E) (x : E) : ℝ := ∫ y, ‖x-y‖ ∂μ
def DMean (μ : Measure E) : ℝ := ∫ p : E×E, ‖p.1-p.2‖ ∂μ.prod μ

theorem distance_slice_integrable (μ : Measure E) [IsFiniteMeasure μ]
    (hi : Integrable (fun z : E => ‖z‖) μ) (x : E) :
    Integrable (fun y => ‖x-y‖) μ := by
  apply ((integrable_const ‖x‖).add hi).mono' (by fun_prop)
  exact Filter.Eventually.of_forall fun y => by
    change ‖‖x-y‖‖≤‖x‖+‖y‖
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sub_le _ _

theorem distance_prod_integrable (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hi : Integrable (fun z : E => ‖z‖) μ) (hj : Integrable (fun z : E => ‖z‖) ν) :
    Integrable (fun p : E×E => ‖p.1-p.2‖) (μ.prod ν) :=
  ((hi.comp_fst ν).add (hj.comp_snd μ)).mono' (by fun_prop) (Filter.Eventually.of_forall (by
    intro p
    change ‖‖p.1-p.2‖‖≤_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sub_le _ _))

theorem dpotential_integrable (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hi : Integrable (fun z : E => ‖z‖) μ) (hj : Integrable (fun z : E => ‖z‖) ν) :
    Integrable (DPotential ν) μ :=
  (distance_prod_integrable μ ν hi hj).integral_prod_left

theorem dpotential_cross (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hi : Integrable (fun z : E => ‖z‖) μ) (hj : Integrable (fun z : E => ‖z‖) ν) :
    (∫ x, DPotential ν x ∂μ) = ∫ x, DPotential μ x ∂ν := by
  unfold DPotential
  rw [integral_integral_swap (distance_prod_integrable μ ν hi hj)]
  simp_rw [norm_sub_rev]

theorem dpotential_mean (μ : Measure E) [IsFiniteMeasure μ]
    (hi : Integrable (fun z : E => ‖z‖) μ) :
    (∫ x, DPotential μ x ∂μ) = DMean μ :=
  integral_integral (distance_prod_integrable μ μ hi hi)

theorem dpotential_lipschitz (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E => ‖z‖) μ) : LipschitzWith 1 (DPotential μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rw [←Real.norm_eq_abs]
  unfold DPotential
  rw [←integral_sub (distance_slice_integrable μ hμ x) (distance_slice_integrable μ hμ y)]
  refine (norm_integral_le_of_norm_le_const (C:=dist x y) ?_).trans_eq (by simp)
  exact Filter.Eventually.of_forall (by
    intro z
    rw [Real.norm_eq_abs,←Real.dist_eq]
    calc
      _ ≤ dist (x-z) (y-z) := by
        simpa only [dist_eq_norm] using dist_norm_norm_le (x-z) (y-z)
      _ = _ := dist_sub_right _ _ _)

theorem dpotential_isometry (μ : Measure E) (L : E ≃ₗᵢ[ℝ] E)
    (hL : μ.map L=μ) (x : E) : DPotential μ (L x)=DPotential μ x := by
  calc
    _ = ∫ y, ‖L x-y‖ ∂(μ.map L) := by rw [hL]; rfl
    _ = ∫ y, ‖L x-L y‖ ∂μ := integral_map L.continuous.measurable.aemeasurable (by fun_prop)
    _ = _ := by unfold DPotential; simp_rw [←L.map_sub,L.norm_map]

theorem dpotential_eq_of_norm_eq (μ : Measure E)
    (h : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L=μ) {x y : E} (hxy : ‖x‖=‖y‖) :
    DPotential μ x=DPotential μ y := by
  let L : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ ({x-y} : Set E)).orthogonal.reflection
  have hL : L x=y := Submodule.reflection_sub hxy
  simpa only [hL] using (dpotential_isometry μ L (h L) x).symm

/-- Ball potential differs from its value on the sphere by at most the
radial displacement. A nonzero point is enough; this is used on an annulus. -/
theorem unitBallPotential_radial_displacement_le
    (e x : E) (he : ‖e‖=1) (hx : x≠0) :
    |DPotential (ConvexDistancePolar.unitBallProb : Measure E) x-
      DPotential (ConvexDistancePolar.unitBallProb : Measure E) e| ≤ |‖x‖-1| := by
  let μ := (ConvexDistancePolar.unitBallProb : Measure E)
  have hfirst : Integrable (fun z : E => ‖z‖) μ := by
    change Integrable (fun z : E => ‖z‖) (ConvexDistancePolar.unitBallProb : Measure E)
    apply Integrable.of_bound (by fun_prop) 1
    have hm := ConvexDistancePolar.normalizedVolume_ae_mem (closedBall (0:E) 1)
      isClosed_closedBall.measurableSet
    change ∀ᵐ z ∂(ConvexDistancePolar.unitBallProb : Measure E), z∈closedBall (0:E) 1 at hm
    filter_upwards [hm] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    simpa only [mem_closedBall,dist_zero_right] using hz
  let y := ‖x‖⁻¹ • x
  have hnorm : 0<‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖y‖=1 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnorm.le),inv_mul_cancel₀ hnorm.ne']
  have hpot := dpotential_eq_of_norm_eq μ
    (fun L => ConvexDistancePolar.unitBallProb_map_isometry L) (hy.trans he.symm)
  have hL := (dpotential_lipschitz μ hfirst).dist_le_mul x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hL
  change |DPotential μ x-DPotential μ e|≤_
  rw [←hpot]
  apply hL.trans_eq
  rw [dist_eq_norm,show x-y=(1-‖x‖⁻¹) • x by unfold y; rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  calc
    _ = |(1-‖x‖⁻¹)*‖x‖| := by rw [abs_mul,abs_of_nonneg (norm_nonneg x)]
    _ = _ := by rw [sub_mul,one_mul,inv_mul_cancel₀ hnorm.ne']

open scoped RealInnerProductSpace in
theorem centered_distance_pair_square (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ)
    (h₂ : Integrable (fun z : E => ‖z‖^2) μ)
    (hc : (∫ z : E, z ∂μ) = 0) :
    (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) = 2 * (∫ z, ‖z‖^2 ∂μ) := by
  have hid : Integrable (fun z : E => z) μ :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).1 h₁
  have hi : Integrable (fun p : E × E => ⟪p.1,p.2⟫) (μ.prod μ) :=
    (h₁.mul_prod h₁).mono' (by fun_prop) (Filter.Eventually.of_forall (by
      intro p
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _))
  have hz : (∫ p : E × E, ⟪p.1,p.2⟫ ∂μ.prod μ) = 0 := by
    rw [integral_prod _ hi]
    have he (x : E) : (∫ y : E, ⟪x,y⟫ ∂μ) = 0 := by
      simpa [innerSL_apply_apply, hc] using (innerSL ℝ x).integral_comp_comm hid
    simp_rw [he, integral_zero]
  have hs : Integrable (fun p : E × E => ‖p.1‖^2 - 2*⟪p.1,p.2⟫) (μ.prod μ) :=
    (h₂.comp_fst μ).sub (hi.const_mul 2)
  simp_rw [norm_sub_sq_real]
  rw [integral_add hs (h₂.comp_snd μ)]
  rw [integral_sub (show Integrable (fun p : E × E => ‖p.1‖^2) (μ.prod μ)
    from h₂.comp_fst μ) (hi.const_mul 2), integral_const_mul, hz]
  rw [integral_prod _ (h₂.comp_fst μ), integral_prod _ (h₂.comp_snd μ)]
  simp
  ring

#print axioms centered_distance_pair_square
#print axioms distance_prod_integrable
#print axioms dpotential_cross
#print axioms unitBallPotential_radial_displacement_le
end ConvexDistancePolarSharp
