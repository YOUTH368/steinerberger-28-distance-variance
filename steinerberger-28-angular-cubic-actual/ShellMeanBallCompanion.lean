/- SPDX-License-Identifier: MIT -/
import ShellBallCompanion

set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
open scoped Topology
namespace VarianceRadialError

private theorem mean_cont_unit_integral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (f : X → ℝ → ℝ) (hf : Continuous f.uncurry) :
    Continuous (fun x => ∫ t in (0:ℝ)..1, f x t) := by
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ))
    hf (isCompact_Icc (a := (0:ℝ)) (b := 1))
  simpa only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
    restrict_Ioc_eq_restrict_Icc] using h

private theorem mean_cont_double_moving_unit (K : ℝ × (ℝ × ℝ) → ℝ) (hK : Continuous K) :
    Continuous (fun u => ∫ v in u..u+1, ∫ w in u..u+1, K (u,v,w)) := by
  let F (u : ℝ) (v w : ℝ) := K (u,v+u,w+u)
  have hF : Continuous (fun p : (ℝ×ℝ) × ℝ => F p.1.1 p.1.2 p.2) := by
    unfold F
    exact hK.comp (by fun_prop)
  have hinner := mean_cont_unit_integral (fun p : ℝ×ℝ => F p.1 p.2) hF
  have houter := mean_cont_unit_integral (fun u v => ∫ w in (0:ℝ)..1, F u v w) hinner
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

/-- The one-sided cubic mean bound extends by continuity to the solid ball. -/
theorem shell_mean_cubic_error_nonneg_inner {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    let d : ℝ := (n:ℝ)+1
    let R := radius n (u+1)
    let P := ∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)
    let M := innerSpaceMean (volumeShellMeasure (Space n) u (u+1))
      (volumeShellMeasure (Space n) u (u+1))
    0 ≤ P-M ∧ P-M ≤ 105*R/(2*(d*(d+2)*(d+4)*(d+6))) := by
  let d : ℝ := (n:ℝ)+1
  let D := d*(d+2)*(d+4)*(d+6)
  let B (u : ℝ) := 105*radius n (u+1)/(2*D)
  let P (u : ℝ) := ∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)
  let M (u : ℝ) := ∫ v in u..u+1, ∫ w in u..u+1, angularVolumeKernel (Space n) v w
  let f (u : ℝ) := P u-M u
  have hP : Continuous P := mean_cont_double_moving_unit _ (continuous_shellApprox_all n)
  have hM : Continuous M := mean_cont_double_moving_unit _ ((continuous_angularVolumeKernel n).comp continuous_snd)
  have hF : Continuous f := hP.sub hM
  have hR : Continuous (radius n) := Real.continuous_rpow_const (by positivity)
  have hB : Continuous B := by unfold B; fun_prop
  have hpos (v : ℝ) (hv : 0 < v) : 0 ≤ f v ∧ f v ≤ B v := by
    have hh := shell_mean_cubic_error hn hv
    dsimp only at hh
    rw [shell_pair_mean_volume_coordinates (Space n) hv.le] at hh
    change 0 ≤ f v ∧ f v ≤ B v
    refine ⟨hh.1,?_⟩
    have hd : 0 < d := by dsimp [d]; positivity
    have hD : 0 < D := by dsimp [D]; positivity
    have he : 2*radius n (v+1)*(105/(4*D)) = B v := by
      dsimp only [B]
      field_simp [hD.ne']; ring
    exact hh.2.trans_eq he
  have hall : 0 ≤ f u ∧ f u ≤ B u := by
    rcases lt_or_eq_of_le hu with hp | hz
    · exact hpos u hp
    · subst u
      let : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      have hav : ∀ᶠ v : ℝ in 𝓝[>] (0:ℝ), 0 < v := self_mem_nhdsWithin
      refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hF.continuousAt.continuousWithinAt
        (hav.mono fun v hv => (hpos v hv).1), ?_⟩
      exact le_of_tendsto_of_tendsto hF.continuousAt.continuousWithinAt
        hB.continuousAt.continuousWithinAt (hav.mono fun v hv => (hpos v hv).2)
  dsimp only
  rw [shell_pair_mean_volume_coordinates (Space n) hu]
  exact hall

#print axioms shell_mean_cubic_error_nonneg_inner
end VarianceRadialError
