/- SPDX-License-Identifier: MIT -/
import ShellVarianceOptimalValue
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
open VarianceCut DistanceVariancePolar VarianceSphereHeight VarianceDGeFive DistanceVarianceSet
namespace VarianceRadialError

private theorem volumeShell_eq_sq_shell (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volumeShell (Space n) ((Real.sqrt a)^(Module.finrank ℝ (Space n)))
      ((Real.sqrt b)^(Module.finrank ℝ (Space n))) =
      shell (E := Space n) a b := by
  have hd : Module.finrank ℝ (Space n) ≠ 0 := by rw [finrank_space]; omega
  ext x
  change ((Real.sqrt a)^Module.finrank ℝ (Space n)≤‖x‖^Module.finrank ℝ (Space n) ∧
      ‖x‖^Module.finrank ℝ (Space n)≤(Real.sqrt b)^Module.finrank ℝ (Space n)) ↔ _
  rw [pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (norm_nonneg _) hd,
    pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) hd,
    ← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt ha,Real.sq_sqrt hb]
  rfl

def unitBallVolume (n : ℕ) : ℝ≥0∞ := (volume : Measure (Space n)) (ball 0 1)

theorem shell_volume_eq_unitBallVolume (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (volume : Measure (Space n)) (volumeShell (Space n) u (u+1)) = unitBallVolume n := by
  let v := unitBallVolume n
  have hv : v ≠ 0 := (unit_volume_pos (Space := Space n)).ne'
  have hvt : v ≠ ∞ := (unit_volume_lt_top (Space := Space n)).ne
  have hm := volumeShellMeasure_mass (Space n) (u:=u) (v:=u+1) hu
  unfold volumeShellMeasure at hm
  rw [Measure.restrict_apply_univ, Measure.smul_apply] at hm
  change v⁻¹ * (volume : Measure (Space n)) (volumeShell (Space n) u (u+1)) = ENNReal.ofReal (u+1-u) at hm
  rw [show u+1-u = 1 by ring, ENNReal.ofReal_one] at hm
  have h := congrArg (fun x : ℝ≥0∞ => v*x) hm
  simpa only [← mul_assoc, ENNReal.mul_inv_cancel hv hvt, one_mul, mul_one] using h

private theorem actualShellVariance_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ actualShellVariance n u := by
  let μ := volumeShellMeasure (Space n) u (u+1)
  have hμ := volumeShellMeasure_one_centered (Space n) hu
  let _ := hμ.probability
  change 0 ≤ pairVariance μ
  exact pairVariance_nonneg μ ((second_iff_pair_second μ).mp hμ.h₂)

theorem normalized_shell_pairEvariance_eq (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    pairEvariance (uniformOn (unitBallVolume n) (volumeShell (Space n) u (u+1))) =
      ENNReal.ofReal (actualShellVariance n u) := by
  let μ := volumeShellMeasure (Space n) u (u+1)
  change pairEvariance μ = _
  have hμ := volumeShellMeasure_one_centered (Space n) hu
  let _ := hμ.probability
  rw [pairEvariance_eq,if_pos ((second_iff_pair_second μ).mp hμ.h₂)]
  rfl

/-- Among all measurable sets with volume equal to that of the Euclidean unit ball,
the minimum extended pair-distance variance is the actual shell infimum.
The attaining shell has positive inner radius in dimension at least five. -/
theorem normalized_borel_optimum_eq_shellInf {n : ℕ} (hn : 5 ≤ n+1) :
    ∃ u > 0, actualShellVariance n u = shellVarianceInf n ∧
      (∀ S : Set (Space n), MeasurableSet S →
        (volume : Measure (Space n)) S = unitBallVolume n →
        ENNReal.ofReal (shellVarianceInf n) ≤ pairEvariance (uniformOn (unitBallVolume n) S)) ∧
      (volume : Measure (Space n)) (volumeShell (Space n) u (u+1)) = unitBallVolume n ∧
      pairEvariance (uniformOn (unitBallVolume n) (volumeShell (Space n) u (u+1))) =
        ENNReal.ofReal (shellVarianceInf n) := by
  let B := unitBallVolume n
  have hB : B ≠ 0 := (unit_volume_pos (Space := Space n)).ne'
  have hBt : B ≠ ∞ := (unit_volume_lt_top (Space := Space n)).ne
  obtain ⟨⟨a,b,ha,hab,hset,hmin⟩,_⟩ :=
    prescribed_volume_dim_ge_five_positive_hole_evariance_minimizer_and_all_optima
      (E := Space n) B hB hBt (by rw [finrank_space]; exact hn)
  let d := Module.finrank ℝ (Space n)
  let u := (Real.sqrt a)^d
  let v := (Real.sqrt b)^d
  have hu : 0 < u := by unfold u; positivity
  have hv : u < v := pow_lt_pow_left₀ (Real.sqrt_lt_sqrt ha.le hab) (Real.sqrt_nonneg _)
    (by dsimp [d]; rw [finrank_space]; omega)
  have he : volumeShell (Space n) u v = shell (E := Space n) a b :=
    volumeShell_eq_sq_shell n ha.le (ha.trans hab).le
  have hM := volumeShellMeasure_mass (Space n) (u:=u) (v:=v) hu.le
  have hvol : (volume : Measure (Space n)) (shell a b) = B := hset.2.1
  unfold volumeShellMeasure at hM
  rw [he, Measure.restrict_apply_univ, Measure.smul_apply, hvol] at hM
  change B⁻¹*B = ENNReal.ofReal (v-u) at hM
  rw [ENNReal.inv_mul_cancel hB hBt] at hM
  have hr := congrArg ENNReal.toReal hM
  rw [ENNReal.toReal_one,ENNReal.toReal_ofReal (sub_nonneg.mpr hv.le)] at hr
  have hv' : v=u+1 := by linarith
  rw [hv'] at he
  have hoptE (S : Set (Space n)) (hS : MeasurableSet S) (hvolS : (volume : Measure (Space n)) S = B) :
      ENNReal.ofReal (actualShellVariance n u) ≤ pairEvariance (uniformOn B S) := by
    rw [← normalized_shell_pairEvariance_eq n hu.le,he]
    exact hmin S hS hvolS
  have hopt (w : ℝ) (hw : 0 ≤ w) : actualShellVariance n u ≤ actualShellVariance n w := by
    have hh := hoptE (volumeShell (Space n) w (w+1)) (volumeShell_measurable _ _ _)
      (shell_volume_eq_unitBallVolume n hw)
    rw [normalized_shell_pairEvariance_eq n hw] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (actualShellVariance_nonneg n hw)).mp hh
  have hsInf : shellVarianceInf n = actualShellVariance n u := by
    unfold shellVarianceInf
    have hbdd : BddBelow (actualShellVariance n '' Ici (0:ℝ)) :=
      ⟨actualShellVariance n u,fun w hw => by obtain ⟨v,hv,rfl⟩ := hw; exact hopt v hv⟩
    have hmem : actualShellVariance n u ∈ actualShellVariance n '' Ici (0:ℝ) := ⟨u,hu.le,rfl⟩
    apply le_antisymm (csInf_le hbdd hmem)
    apply le_csInf ⟨_,hmem⟩
    intro w hw
    obtain ⟨v,hv,rfl⟩ := hw
    exact hopt v hv
  refine ⟨u,hu,hsInf.symm,?_,shell_volume_eq_unitBallVolume n hu.le,?_⟩
  · intro S hS hvolS
    rw [hsInf]
    exact hoptE S hS hvolS
  · rw [normalized_shell_pairEvariance_eq n hu.le,hsInf]

/-- The attained minimum extended variance over every measurable set
with volume equal to the unit Euclidean ball has the optimized second-order
expansion. The minimizing shell is an actual competitor, not just a radial
comparison model. -/
theorem normalized_borel_optimal_value_taylor {n : ℕ} (hn : 1440 ≤ n+1)
    {r : ℝ} (hr : 0 < r) (hroot : ShellHighDimScalar.zcoth r = 3/2) :
    ∃ u > 0,
      let S := volumeShell (Space n) u (u+1)
      let v := unitBallVolume n
      let V := pairEvariance (uniformOn v S)
      let t : ℝ := 1/((n:ℝ)+1)
      MeasurableSet S ∧ (volume : Measure (Space n)) S = v ∧ V ≠ ∞ ∧
        (∀ T : Set (Space n), MeasurableSet T → (volume : Measure (Space n)) T = v →
          V ≤ pairEvariance (uniformOn v T)) ∧
        |V.toReal-(t/2+t^2*(r^2-Real.log (2*Real.sinh r)-5/16))| ≤ 5000*t^3 := by
  obtain ⟨u,hu,hInf,hmin,hvol,he⟩ := normalized_borel_optimum_eq_shellInf (n := n) (by omega)
  refine ⟨u,hu,?_⟩
  dsimp only
  refine ⟨volumeShell_measurable _ _ _,hvol,?_,?_,?_⟩
  · rw [he]
    exact ENNReal.ofReal_ne_top
  · intro T hT hv
    rw [he]
    exact hmin T hT hv
  · have hnn : 0 ≤ shellVarianceInf n := hInf ▸ actualShellVariance_nonneg n hu.le
    rw [he,ENNReal.toReal_ofReal hnn]
    exact shell_variance_inf_root_taylor hn hr hroot

#print axioms shell_volume_eq_unitBallVolume
#print axioms normalized_shell_pairEvariance_eq
#print axioms normalized_borel_optimum_eq_shellInf
#print axioms normalized_borel_optimal_value_taylor
end VarianceRadialError
