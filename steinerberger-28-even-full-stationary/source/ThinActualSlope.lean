/- SPDX-License-Identifier: MIT -/
import UniqueDGe33Final
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal Interval
namespace DistanceVariancePolar
open VarianceCut VarianceDGeFive VarianceQuantitativeConcavity

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Strict actual window-variance slope whenever the exact angular/radial
upper-bound product is less than one. No high-dimensional threshold
is required. The product is explicit in the two endpoint radii. -/
theorem thin_actual_window_deriv_pos {u : ℝ} (hu : 0 < u)
    (hbound : let d := (Module.finrank ℝ E : ℝ)
      let p := d⁻¹
      let R := (u+1)^p
      let a := u^p
      let δ := (R-a)/(R+a)
      (1+δ^2)*(1-((1-δ^2)/(1+δ^2))^2/(8*d))^2*
        (2*(∫ x : ℝ in u..u+1, x^p)/(R+a)) < 1) :
    0 < deriv (scalarShellVar E) u := by
  let n := Module.finrank ℝ E
  let d : ℝ := n
  let p := d⁻¹
  let R := (u+1)^p
  let a := u^p
  let δ := (R-a)/(R+a)
  let H := angularGapAverage E δ
  let Er := ∫ x : ℝ in u..u+1, x^p
  let K (q : ℝ×ℝ) := angularVolumeKernel E q.1 q.2
  let m := scalarShellMean E u
  let slope := 2*(windowPotential K u (u+1)-windowPotential K u u)
  have dp : 0 < d := by unfold d n; exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℝ E)
  have pp : 0 < p := inv_pos.mpr dp
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have haR : a<R := Real.rpow_lt_rpow hu.le (by linarith) pp
  have hv : 0 < R+a := by positivity
  have hgap : 0 < R-a := sub_pos.mpr haR
  have hδ₀ : 0 ≤ δ := div_nonneg hgap.le hv.le
  have hδ₁ : δ ≤ 1 := (div_le_one hv).mpr (by linarith)
  have hH₀ : 0 ≤ H := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hEr₀ : 0 ≤ Er := intervalIntegral.integral_nonneg (by linarith) (fun x hx =>
    Real.rpow_nonneg (hu.le.trans hx.1) _)
  have hm : 0 ≤ m := by
    rw [show m=innerSpaceMean (volumeShellMeasure E u (u+1)) (volumeShellMeasure E u (u+1)) from
      (shell_pair_mean_volume_coordinates E hu.le).symm]
    exact integral_nonneg fun _ => norm_nonneg _
  have hSlopeD : deriv (scalarShellMean E) u=slope := by
    exact (kernelWindow_diagonal_hasDerivAt (continuous_angularVolumeKernel E)
      (angularVolumeKernel_symmetric (E:=E)) u).deriv
  have hM : m ≤ 2*H*Er := by
    change scalarShellMean E u ≤ 2*H*unitWindow (fun x => x^p) u
    rw [show scalarShellMean E u =
      innerSpaceMean (volumeShellMeasure E u (u+1)) (volumeShellMeasure E u (u+1)) from
       (shell_pair_mean_volume_coordinates E hu.le).symm]
    exact shell_pair_mean_thin_upper E hu
  have hS : slope ≤ 2*H*(R-a) := by
    have hEq : (fun v => innerSpaceMean (volumeShellMeasure E v (v+1)) (volumeShellMeasure E v (v+1))) =ᶠ[𝓝 u]
        scalarShellMean E := by
      filter_upwards [eventually_gt_nhds hu] with v hv
      exact shell_pair_mean_volume_coordinates E hv.le
    have h := shell_pair_mean_thin_deriv_upper E hu
    dsimp only at h
    rw [hEq.deriv_eq, hSlopeD] at h
    exact h
  have hH : H ≤ Real.sqrt ((1+δ^2)/2)*(1-((1-δ^2)/(1+δ^2))^2/(8*d)) := by
    have h := angularGapAverage_upper E hδ₀ hδ₁ (fun _ hx => pair_sqrt_tangent hx)
    change H ≤ _ at h ⊢
    convert h using 1; ring
  have hA : 2*H^2 ≤ (1+δ^2)*(1-((1-δ^2)/(1+δ^2))^2/(8*d))^2 := by
    have hHH := pow_le_pow_left₀ hH₀ hH 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hHH
    linarith only [hHH]
  have h1 := (mul_le_mul_of_nonneg_left hS hm).trans
      (mul_le_mul_of_nonneg_right hM (by positivity : 0≤2*H*(R-a)))
  have hB := mul_le_mul_of_nonneg_right hA (show 0 ≤ 2*Er/(R+a) by positivity)
  have hbound' : (1+δ^2)*(1-((1-δ^2)/(1+δ^2))^2/(8*d))^2*(2*Er/(R+a)) < 1 := hbound
  have hP := mul_lt_mul_of_pos_right (hB.trans_lt hbound')
    (show 0 < (R-a)*(R+a) by positivity)
  have hQ : 2 * H^2 * (2*Er/(R+a))*((R-a)*(R+a)) =
      (2*H*Er)*(2*H*(R-a)) := by field_simp [hv.ne']
  rw [hQ] at hP
  have hE : 1*((R-a)*(R+a))=R^2-a^2 := by ring
  rw [hE] at hP
  have hno := h1.trans_lt hP
  rw [(scalarShellVar_hasDerivAt E u).deriv]
  change 0 < 2*(R^2-a^2)-4*m*(windowPotential K u (u+1)-windowPotential K u u)
  unfold slope at hno
  linarith only [hno]

#print axioms thin_actual_window_deriv_pos
end DistanceVariancePolar
