/- SPDX-License-Identifier: MIT -/
import EvenSlidingIntervalAntitone
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Set MeasureTheory
namespace ConvexDistancePolar

/-- For each horizontal strip of a disk, convolution with a continuous
radial decreasing function decreases as the center slides along the axis. -/
theorem planar_disk_slice_antitone (k : ℝ → ℝ) (hk : Continuous k)
    (hm : AntitoneOn k (Ici 0)) (y A : ℝ) (hA : 0 ≤ A) :
    AntitoneOn (fun r : ℝ =>
      ∫ x in (-A)..A, k (Real.sqrt ((r-x)^2+y^2))) (Ici 0) := by
  let h (t : ℝ) := k (Real.sqrt (t^2+y^2))
  have hc : Continuous h := hk.comp (Real.continuous_sqrt.comp (by fun_prop))
  have he : Function.Even h := by
    intro t
    simp [h]
  have ha : AntitoneOn h (Ici 0) := by
    intro x hx z hz hxz
    have hx0 : 0 ≤ x := hx
    have hz0 : 0 ≤ z := hz
    exact hm (show Real.sqrt (x^2+y^2) ∈ Ici 0 from mem_Ici.mpr (Real.sqrt_nonneg _))
      (show Real.sqrt (z^2+y^2) ∈ Ici 0 from mem_Ici.mpr (Real.sqrt_nonneg _))
      (Real.sqrt_le_sqrt (by nlinarith))
  have hslide := even_sliding_interval_integral_antitone h hc he ha hA
  have hEq (r : ℝ) :
      (∫ x in (-A)..A, k (Real.sqrt ((r-x)^2+y^2))) = ∫ t in (r-A)..(r+A), h t := by
    change (∫ x in (-A)..A, h (r-x)) = _
    rw [intervalIntegral.integral_comp_sub_left, sub_neg_eq_add]
  intro r hr s hs hrs
  change (∫ x in (-A)..A, k (Real.sqrt ((s-x)^2+y^2))) ≤
    ∫ x in (-A)..A, k (Real.sqrt ((r-x)^2+y^2))
  rw [hEq s, hEq r]
  exact hslide hr hs hrs

#print axioms planar_disk_slice_antitone
end ConvexDistancePolar
