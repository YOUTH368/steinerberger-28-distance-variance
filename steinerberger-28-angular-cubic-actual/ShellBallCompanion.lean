/- SPDX-License-Identifier: MIT -/
import ShellKernelBoundary
import ShellSecondMoment

set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
open scoped Topology

namespace VarianceRadialError

private theorem cont_unit_integral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (f : X → ℝ → ℝ) (hf : Continuous f.uncurry) :
    Continuous (fun x => ∫ t in (0:ℝ)..1, f x t) := by
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ))
    hf (isCompact_Icc (a := (0:ℝ)) (b := 1))
  simpa only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
    restrict_Ioc_eq_restrict_Icc] using h

private theorem cont_double_moving_unit (K : ℝ × (ℝ × ℝ) → ℝ) (hK : Continuous K) :
    Continuous (fun u => ∫ v in u..u+1, ∫ w in u..u+1, K (u,v,w)) := by
  let F (u : ℝ) (v w : ℝ) := K (u,v+u,w+u)
  have hF : Continuous (fun p : (ℝ×ℝ) × ℝ => F p.1.1 p.1.2 p.2) := by
    unfold F
    exact hK.comp (by fun_prop)
  have hinner := cont_unit_integral (fun p : ℝ×ℝ => F p.1 p.2) hF
  have houter := cont_unit_integral (fun u v => ∫ w in (0:ℝ)..1, F u v w) hinner
  have hident (u : ℝ) :
      (∫ v in (0:ℝ)..1, ∫ w in (0:ℝ)..1, F u v w) =
        ∫ v in u..u+1, ∫ w in u..u+1, K (u,v,w) := by
    have hi (v : ℝ) : (∫ w in (0:ℝ)..1, F u v w) =
        ∫ w in u..u+1, K (u,v+u,w) := by
      simpa only [F, zero_add, add_comm (1:ℝ) u] using
        (intervalIntegral.integral_comp_add_right (fun w : ℝ => K (u,v+u,w)) (a := 0) (b := 1) u)
    simp_rw [hi]
    simpa only [zero_add, add_comm (1:ℝ) u] using
      (intervalIntegral.integral_comp_add_right (fun v : ℝ => ∫ w in u..u+1, K (u,v,w)) (a := 0) (b := 1) u)
  simpa only [hident] using houter

private def cubicIntegral (n : ℕ) (u : ℝ) : ℝ :=
  ∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)

private def actualKernelIntegral (n : ℕ) (u : ℝ) : ℝ :=
  ∫ v in u..u+1, ∫ w in u..u+1, angularVolumeKernel (Space n) v w

private theorem cubicIntegral_cont (n : ℕ) : Continuous (cubicIntegral n) :=
  cont_double_moving_unit _ (continuous_shellApprox_all n)

private theorem actualKernelIntegral_cont (n : ℕ) : Continuous (actualKernelIntegral n) :=
  cont_double_moving_unit _ ((continuous_angularVolumeKernel n).comp continuous_snd)

/-- Same one-sided bound, now including the degenerate inner radius u=0.
The nonempty solid ball is the limit of shells in normalized volume coordinates. -/
theorem shell_variance_cubic_error_nonneg_inner {n : ℕ} (hn : 2 ≤ n)
    {u : ℝ} (hu : 0 ≤ u) :
    let d : ℝ := (n:ℝ)+1
    let R := radius n (u+1)
    let μ := volumeShellMeasure (Space n) u (u+1)
    let P := ∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)
    let A := 2 * (((u+1)^(1+2/d)-u^(1+2/d))/(1+2/d)) - P^2
    0 ≤ pairDistanceVariance μ - A ∧
      pairDistanceVariance μ - A ≤ 210 * R^2 / (d*(d+2)*(d+4)*(d+6)) := by
  let d : ℝ := (n:ℝ)+1
  let D := d*(d+2)*(d+4)*(d+6)
  let B (u : ℝ) := 210 * (radius n (u+1))^2 / D
  let f (u : ℝ) := (cubicIntegral n u)^2-(actualKernelIntegral n u)^2
  have hF : Continuous f := ((cubicIntegral_cont n).pow 2).sub ((actualKernelIntegral_cont n).pow 2)
  have hR : Continuous (radius n) := Real.continuous_rpow_const (by positivity)
  have hB : Continuous B := by unfold B; fun_prop
  let L (v : ℝ) :=
    pairDistanceVariance (volumeShellMeasure (Space n) v (v+1)) -
        (2 * (((v+1)^(1+2/d)-v^(1+2/d))/(1+2/d)) - (cubicIntegral n v)^2)
  have heq (v : ℝ) (hv : 0 ≤ v) : L v = f v := by
    unfold L pairDistanceVariance
    rw [shell_pair_second_moment (n := n) hv, shell_pair_mean_volume_coordinates (Space n) hv]
    unfold f actualKernelIntegral d
    ring
  have hpos (v : ℝ) (hv : 0 < v) : 0 ≤ f v ∧ f v ≤ B v := by
    have hh := shell_variance_cubic_error_explicit_second hn hv
    change 0 ≤ L v ∧ L v ≤ B v at hh
    rw [heq v hv.le] at hh
    exact hh
  have hall : 0 ≤ f u ∧ f u ≤ B u := by
    rcases lt_or_eq_of_le hu with hp | hzero
    · exact hpos u hp
    · subst u
      let : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      have hav : ∀ᶠ v : ℝ in 𝓝[>] (0:ℝ), 0 < v := self_mem_nhdsWithin
      refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hF.continuousAt.continuousWithinAt
        (hav.mono fun v hv => (hpos v hv).1), ?_⟩
      exact le_of_tendsto_of_tendsto hF.continuousAt.continuousWithinAt
        hB.continuousAt.continuousWithinAt (hav.mono fun v hv => (hpos v hv).2)
  change 0 ≤ L u ∧ L u ≤ B u
  rw [heq u hu]
  exact hall

#print axioms shell_variance_cubic_error_nonneg_inner
end VarianceRadialError
