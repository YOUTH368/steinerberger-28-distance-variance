/- SPDX-License-Identifier: MIT -/
import PlanarDiskConvolutionAntitone
import PlanarRadialConcavityScalar
import PlanarRegularizedKernelAverageNarrow
import ConvexGeometryCore
import UnitBallConvexVarianceStabilityNarrow
import IsometryTransportCore
import DimThreeComparisonCriterionNarrow
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
set_option warningAsError true
noncomputable section
open Set MeasureTheory Metric Filter
open scoped ENNReal Laplacian Topology
namespace ConvexDistancePolar
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage

private theorem disk_unitBall_firstMoment :
    Integrable (fun x : ℂ => ‖x‖) (unitBallProb : Measure ℂ) :=
  (finite_moments_of_unitBall_restriction (volume : Measure ℂ)
    (unitBallProb : Measure ℂ) (closedBall 0 1) isClosed_closedBall.measurableSet
    subset_rfl ((volume : Measure ℂ) (closedBall 0 1))⁻¹ rfl).1

/-- The smooth regularized actual normalized disk potential is concave
as a function of squared radius. -/
theorem regularized_disk_squared_radius_concave (ε : ℝ) (he : 0 < ε) :
    ConcaveOn ℝ (Ici 0) (fun s : ℝ =>
      kernelAverage (unitBallProb : Measure ℂ) (radialPower ε (1/2))
        (Real.sqrt s • (1 : ℂ))) := by
  let ν := (unitBallProb : Measure ℂ)
  let f := kernelAverage ν (radialPower ε (1/2))
  let F (r : ℝ) := f (r • (1:ℂ))
  let L (r : ℝ) := Δ f (r • (1:ℂ))
  have hfΔ := laplacian_radialPower_average ν ε (1/2) he le_rfl
    (regularized_norm_translate_integrable ν ε he disk_unitBall_firstMoment)
  have hF : ContDiff ℝ 2 F := hfΔ.1.comp (contDiff_id.smul contDiff_const)
  have hrad (z : ℂ) : f z = f (‖z‖ • (1:ℂ)) := by
    apply kernelAverage_radial ν _ (radialPower_smooth ε _ he).continuous
    · intro x y hxy
      simp [radialPower,hxy]
    · exact unitBallProb_map_isometry
    · simp
  have hEq (r : ℝ) (hr : 0 < r) : L r = deriv (deriv F) r + deriv F r / r := by
    have h := laplacian_radial_restriction f hfΔ.1 (1:ℂ) (by simp) hrad r hr
    change L r = deriv (deriv F) r + ((Module.finrank ℝ ℂ : ℝ)-1)/r*deriv F r at h
    rw [Complex.finrank_real_complex] at h
    norm_num at h
    simpa [div_eq_mul_inv, mul_comm] using h
  let k (t : ℝ) := (t^2+ε)^(-1/2:ℝ) + ε*(t^2+ε)^(-3/2:ℝ)
  have hk : Continuous k := by
    have hC (q : ℝ) : Continuous (fun t : ℝ => (t^2+ε)^q) :=
      have hb : Continuous (fun t : ℝ => t^2+ε) := (continuous_pow 2).add continuous_const
      hb.rpow_const (fun t => Or.inl (show t^2+ε ≠ 0 by positivity))
    exact (hC _).add (continuous_const.mul (hC _))
  have hkm : AntitoneOn k (Ici 0) := by
    intro r hr s hs hrs
    have hr0 : 0 ≤ r := hr
    have hs0 : 0 ≤ s := hs
    have hq : r^2+ε ≤ s^2+ε := by nlinarith
    exact add_le_add (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by norm_num))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by norm_num)) he.le)
  have hΔ (r : ℝ) : L r = (((volume : Measure ℂ) (closedBall 0 1))⁻¹).toReal *
      (∫ z : ℂ in closedBall 0 1, k ‖(r:ℂ)-z‖) := by
    change Δ f (r • (1:ℂ)) = _
    unfold f
    have hK : Δ (radialPower (E := ℂ) ε (1/2)) =
        fun z : ℂ => k ‖z‖ := by
      rw [laplacian_regularized_norm ε he]
      funext z
      norm_num [Complex.finrank_real_complex, radialPower, k, smul_eq_mul]
    rw [hfΔ.2,hK]
    unfold kernelAverage ν unitBallProb
    rw [integral_smul_measure]
    simp only [smul_eq_mul, Complex.real_smul, mul_one]
  have hL : AntitoneOn L (Ioi 0) := by
    intro r hr s hs hrs
    rw [hΔ s,hΔ r]
    exact mul_le_mul_of_nonneg_left
      (disk_convolution_antitone k hk hkm (show r ∈ Ici 0 from mem_Ici.mpr (mem_Ioi.mp hr).le)
        (show s ∈ Ici 0 from mem_Ici.mpr (mem_Ioi.mp hs).le) hrs) ENNReal.toReal_nonneg
  exact planar_radial_squared_profile_concave F L hF hL hEq

/-- Removing the positive regularization preserves the global concavity
of the actual uniform disk potential, including the origin. -/
theorem actual_disk_squared_radius_concave :
    ConcaveOn ℝ (Ici 0) (fun s : ℝ =>
      ∫ z : ℂ, ‖Real.sqrt s • (1:ℂ)-z‖ ∂(unitBallProb : Measure ℂ)) := by
  let ν := (unitBallProb : Measure ℂ)
  let P (s : ℝ) := kernelAverage ν (fun w : ℂ => ‖w‖) (Real.sqrt s • (1:ℂ))
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  let F (n : ℕ) (s : ℝ) := kernelAverage ν (radialPower (ε n) (1/2)) (Real.sqrt s • (1:ℂ))
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hlim (s : ℝ) : Tendsto (fun n => F n s) atTop (𝓝 (P s)) := by
    have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hs0 : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ ε) atTop (𝓝 0)
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp h0)
    have hu := (tendsto_const_nhds (x := P s)).add hs0
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · intro n
      exact (regularized_norm_kernel_average_bound ν (ε n) (hε n) disk_unitBall_firstMoment _).1
    · intro n
      unfold F P
      simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] using
        (regularized_norm_kernel_average_bound ν (ε n) (hε n) disk_unitBall_firstMoment
          (Real.sqrt s • (1:ℂ))).2
  change ConcaveOn ℝ (Ici 0) P
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hle (n : ℕ) : a • F n x + b • F n y ≤ F n (a • x+b • y) :=
    (regularized_disk_squared_radius_concave (ε n) (hε n)).2 hx hy ha hb hab
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.smul (hlim x)).add
    (tendsto_const_nhds.smul (hlim y))) (hlim _) (Filter.Eventually.of_forall hle)

#print axioms regularized_disk_squared_radius_concave
#print axioms actual_disk_squared_radius_concave
end ConvexDistancePolar
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Dilation on the underlying law preserves the squared-radius concavity of a norm potential. -/
theorem dimTwo_scaled_radius_potential_eq (μ : Measure E) (e : E) {r : ℝ} (hr : 0 < r)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ z : E, ‖Real.sqrt s • e - z‖ ∂(μ.map (fun x : E => r • x))) =
      r * (∫ z : E, ‖Real.sqrt (s/r^2) • e - z‖ ∂μ) := by
  have hg : Continuous (fun z : E => ‖Real.sqrt s • e-z‖) := by fun_prop
  rw [integral_map (by fun_prop : Measurable (fun x : E => r • x)).aemeasurable
    hg.stronglyMeasurable.aestronglyMeasurable]
  have hsq : Real.sqrt s = r*Real.sqrt (s/r^2) := by
    rw [Real.sqrt_div hs, Real.sqrt_sq hr.le]
    field_simp
  simp_rw [hsq, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rw [integral_const_mul]

theorem dimTwo_scaled_radius_potential_concave (μ : Measure E) (e : E) {r : ℝ} (hr : 0 < r)
    (hC : ConcaveOn ℝ (Ici 0) (fun s : ℝ => ∫ z : E, ‖Real.sqrt s • e-z‖ ∂μ)) :
    ConcaveOn ℝ (Ici 0) (fun s : ℝ =>
      ∫ z : E, ‖Real.sqrt s • e - z‖ ∂(μ.map (fun x : E => r • x))) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hxy : 0 ≤ a • x + b • y := add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')
  dsimp only
  rw [dimTwo_scaled_radius_potential_eq μ e hr hx', dimTwo_scaled_radius_potential_eq μ e hr hy',
    dimTwo_scaled_radius_potential_eq μ e hr hxy]
  have h := hC.2 (show x/r^2 ∈ Ici 0 from div_nonneg hx' (sq_nonneg _))
    (show y/r^2 ∈ Ici 0 from div_nonneg hy' (sq_nonneg _)) ha hb hab
  have heq : (a • x + b • y)/r^2 = a • (x/r^2)+b • (y/r^2) := by
    simp only [smul_eq_mul]
    ring
  rw [heq]
  dsimp only at h
  simp only [smul_eq_mul] at h ⊢
  nlinarith only [mul_le_mul_of_nonneg_left h hr.le]

#print axioms dimTwo_scaled_radius_potential_concave
end ConvexDistancePolar

set_option warningAsError true
noncomputable section
open Set MeasureTheory VarianceCut

namespace ConvexDistancePolar
open VarianceMixture
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- It suffices to check squared-radius concavity of the normalized uniform
unit-ball potential on one unit axis; scaling and rotational invariance give
the comparison criterion for all positive dilations. -/
theorem dimTwo_unitBall_comparison_of_concavity (e : E) (he : ‖e‖ = 1)
    (hC : ConcaveOn ℝ (Ici 0) (fun s : ℝ =>
      ∫ z : E, ‖Real.sqrt s • e-z‖ ∂(unitBallProb : Measure E))) :
    UnitBallMomentVarianceComparison E := by
  intro α β hαprob hβprob ν hνprob hα hβ hα₂ hβ₂ hαc hβc hrot hs0 hsI hmpos hLaw hmap
  apply pair_variance_ge_of_radius_law_given_concavity α β (unitBallProb : Measure E) ν
    hα hβ hα₂ hβ₂ hαc hβc hrot hs0 hsI hmpos e he ?_ hLaw hmap
  rw [hmap]
  exact dimTwo_scaled_radius_potential_concave _ _ (Real.sqrt_pos.2 hmpos) hC

#print axioms dimTwo_unitBall_comparison_of_concavity
end ConvexDistancePolar

set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Rather than transporting the final inequality, transport the actual disk
potential to any real 2-dimensional Hilbert space; geometry remains native. -/
theorem dimTwo_unitBall_comparison_from_complex_potential
    (hd : Module.finrank ℝ E = 2)
    (hDisk : ConcaveOn ℝ (Ici 0) (fun s : ℝ =>
      ∫ z : ℂ, ‖Real.sqrt s • (1:ℂ)-z‖ ∂(unitBallProb : Measure ℂ))) :
    UnitBallMomentVarianceComparison E := by
  let L : E ≃ₗᵢ[ℝ] ℂ := modelIsometry (hd.trans Complex.finrank_real_complex.symm)
  let e := L.symm (1:ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  have hpre : L ⁻¹' closedBall (0:ℂ) 1 = closedBall (0:E) 1 := by
    rw [isometry_preimage_closedBall,map_zero]
  have hmap : (unitBallProb : Measure E).map L = unitBallProb := by
    change (normalizedVolume (closedBall (0:E) 1)).map L = normalizedVolume (closedBall (0:ℂ) 1)
    rw [← hpre]
    exact normalizedVolume_map_isometry L _ isClosed_closedBall.measurableSet
  apply dimTwo_unitBall_comparison_of_concavity e he
  apply hDisk.congr
  intro s _
  change (∫ z : ℂ, ‖Real.sqrt s • (1:ℂ)-z‖ ∂(unitBallProb : Measure ℂ)) =
    ∫ z : E, ‖Real.sqrt s • e-z‖ ∂(unitBallProb : Measure E)
  rw [← hmap, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with z
  have hnorm := L.norm_map (Real.sqrt s • e-z)
  rw [L.map_sub,L.map_smul,show L e = 1 by simp [e]] at hnorm
  exact hnorm

#print axioms dimTwo_unitBall_comparison_from_complex_potential
end ConvexDistancePolar

set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem actual_finrank_two_unitBall_comparison (hd : Module.finrank ℝ E = 2) :
    UnitBallMomentVarianceComparison E :=
  dimTwo_unitBall_comparison_from_complex_potential hd actual_disk_squared_radius_concave

/-- Unconditional quantitative convex stability in arbitrary real dimension two,
for actual IID pair-distance variance and normalized ambient Haar volume. -/
theorem actual_finrank_two_variance_quadratic_deficit
    (hd : Module.finrank ℝ E = 2)
    (K : Set E) (hcv : Convex ℝ K)
    (h0 : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        (2:ℝ) * VarianceCut.pairDistanceVariance (normalizedVolume B) * δ^2 ≤
          VarianceCut.pairDistanceVariance (normalizedVolume K) -
            VarianceCut.pairDistanceVariance (normalizedVolume B) := by
  have h := convex_centroid_ball_variance_quadratic_deficit_of_unitBallMoment K hcv h0 hfin
    (by rw [hd]) (actual_finrank_two_unitBall_comparison hd)
  norm_num [hd] at h
  exact h

#print axioms actual_finrank_two_unitBall_comparison
#print axioms actual_finrank_two_variance_quadratic_deficit
end ConvexDistancePolar
