/- SPDX-License-Identifier: MIT -/
import InwardLocalizedCap
set_option warningAsError true
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace SharpMomentGeometry
open InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Positive fixed cap contribution at fractional depth τ of the
ambient small Hausdorff scale. Half the exact asymptotic is sufficient. -/
def inwardLevelCapCoefficient (e:E) (τ:ℝ) : ℝ :=
  τ^(((Module.finrank ℝ E:ℝ)+3)/2)*(capCoefficient e/2)

theorem inward_level_cap_coefficient_pos (e:E) {τ:ℝ} (hτ:0<τ) :
    0 < inwardLevelCapCoefficient e τ := by
  unfold inwardLevelCapCoefficient
  exact mul_pos (Real.rpow_pos_of_pos hτ _) (div_pos (inward_cap_coefficient_pos e) (by norm_num))

/-- Exact cap asymptotic transferred uniformly to arbitrary varying unit
normals and the fractional inward depth τh. -/
theorem inward_scaled_cap_eventual_lower
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (H:ι→ℝ)
    (hPos:∀ᶠ i in l,0<H i) (hH:Tendsto H l (𝓝 0))
    (τ:ℝ) (hτ:0<τ) :
    ∀ᶠ i in l, ∀ g:E, ‖g‖=1 →
      inwardLevelCapCoefficient e₀ τ ≤
      capNormalizedDefect g (τ*H i)/((H i)^(((Module.finrank ℝ E:ℝ)+3)/2)) := by
  let p : ℝ := ((Module.finrank ℝ E:ℝ)+3)/2
  have hT : Tendsto (fun i=>τ*H i) l (𝓝 0) := by simpa using hH.const_mul τ
  have hT' : Tendsto (fun i=>τ*H i) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hT,hPos.mono (fun i hi=>mul_pos hτ hi)⟩
  have hlim := (actual_inward_cap_limit e₀ he₀ hd).comp hT'
  have hC : 0<capCoefficient e₀ := inward_cap_coefficient_pos e₀
  have hCap := hlim.eventually (Ioi_mem_nhds (show capCoefficient e₀/2<capCoefficient e₀ by linarith))
  have hsmall := hT.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hPos,hCap,hsmall] with i hi hcap hs
  intro g hg
  change capCoefficient e₀/2<capNormalizedDefect e₀ (τ*H i)/(τ*H i)^p at hcap
  have hr : 0<τ*H i := mul_pos hτ hi
  have hbound := (lt_div_iff₀ (Real.rpow_pos_of_pos hr p)).1 hcap
  change inwardLevelCapCoefficient e₀ τ ≤ capNormalizedDefect g (τ*H i)/(H i)^p
  rw [←capNormalizedDefect_direction_independent e₀ g he₀ hg hr.le hs.le hd]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hi p)).2
  unfold inwardLevelCapCoefficient
  change (τ^p*(capCoefficient e₀/2))*(H i)^p ≤ _
  rw [Real.mul_rpow hτ.le hi.le] at hbound
  refine (show τ^p*(capCoefficient e₀/2)*(H i)^p=(capCoefficient e₀/2)*(τ^p*(H i)^p) by ring).trans_le hbound.le

end SharpMomentGeometry
#print axioms SharpMomentGeometry.inward_level_cap_coefficient_pos
#print axioms SharpMomentGeometry.inward_scaled_cap_eventual_lower
