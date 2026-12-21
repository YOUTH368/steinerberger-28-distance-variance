/- SPDX-License-Identifier: MIT -/
import FixedRadiiCubic

set_option warningAsError true
noncomputable section
open MeasureTheory Set Metric DistanceVariancePolar VarianceSphereHeight

namespace VarianceRadialError

/-- Joint continuity of the true angular kernel in the two volume coordinates. -/
theorem continuous_angularVolumeKernel (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => angularVolumeKernel (Space n) p.1 p.2) := by
  let E := Space n
  let Q := sphere (0:E) 1
  let d := (Module.finrank ℝ E : ℝ)⁻¹
  let _ := sphereLaw_probability E
  let : CompactSpace Q := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hrad : Continuous (fun v : ℝ => v^d) := Real.continuous_rpow_const (by dsimp [d]; positivity)
  let f (p : ℝ×ℝ) (ω : Q) := ((p.1^d) • ω.1, p.2^d)
  have hf : Continuous f.uncurry := by
    change Continuous (fun p : (ℝ×ℝ) × Q => ((p.1.1^d) • p.2.1, p.1.2^d))
    fun_prop
  let v (p : ℝ×ℝ) (ω : Q) := ∫ η : Q, ‖(f p ω).1-(f p ω).2 • η.1‖ ∂sphereLaw E
  have hv : Continuous v.uncurry := (spherePotential_lipschitz E).continuous.comp hf
  have h := continuous_parametric_integral_of_continuous (μ := sphereLaw E) hv
    (isCompact_univ (X := Q))
  rw [Measure.restrict_univ] at h
  exact h

#print axioms continuous_angularVolumeKernel
end VarianceRadialError
