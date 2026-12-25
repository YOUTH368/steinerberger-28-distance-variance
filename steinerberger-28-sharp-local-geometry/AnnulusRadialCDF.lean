/- SPDX-License-Identifier: MIT -/
import RadialAnnulusHaarVolume
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact normalized volume of the part of a calibrated annulus lying
inside a closed ball of radius r. This gives its radial distribution
function, including r below or above the annulus. -/
theorem transverse_annulus_masked_volume
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {a b r:ℝ} (ha:0≤a) (hab:a≤b) (hr:0≤r) :
    (volume:Measure (ℝ∙e)ᗮ).real (radialAnnulus a b∩closedBall 0 r) /
      (volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1) =
      max 0 ((min b r)^(Module.finrank ℝ E-1)-a^(Module.finrank ℝ E-1)) := by
  let F := (ℝ∙e)ᗮ
  let m := Module.finrank ℝ E-1
  have hb : 0≤b := ha.trans hab
  have hmin : 0≤min b r := le_min hb hr
  by_cases h : a≤min b r
  · have heq : (radialAnnulus a b : Set F)∩closedBall 0 r = radialAnnulus a (min b r) := by
      ext y
      simp only [radialAnnulus,mem_inter_iff,mem_ofPred_eq,mem_closedBall,dist_zero_right,le_min_iff]
      tauto
    rw [heq,transverse_radialAnnulus_normalized_haar_volume e he hd ha h]
    rw [max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ ha h m))]
  · have hempty : (radialAnnulus a b : Set F)∩closedBall 0 r=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyA : a≤‖y‖ ∧ ‖y‖≤b := hy.1
      have hyR : ‖y‖≤r := by simpa only [mem_closedBall,dist_zero_right] using hy.2
      exact h (hyA.1.trans (le_min hyA.2 hyR))
    rw [hempty,measureReal_empty,zero_div]
    rw [max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hmin (le_of_not_ge h) m))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem transverse_annulus_positive_radial_mass
    (hd:2≤Module.finrank ℝ E) {a b:ℝ} (ha:0≤a) (hab:a<b) :
    0<b^(Module.finrank ℝ E-1)-a^(Module.finrank ℝ E-1) := by
  have hm : Module.finrank ℝ E-1≠0 := by omega
  exact sub_pos.mpr (pow_lt_pow_left₀ hab ha hm)

end OutwardTopGraph
#print axioms OutwardTopGraph.transverse_annulus_masked_volume
#print axioms OutwardTopGraph.transverse_annulus_positive_radial_mass
