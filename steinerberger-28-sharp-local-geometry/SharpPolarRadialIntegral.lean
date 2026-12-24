/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace SharpVarianceLocal

/-- Exact truncated radial moment of the Haar polar radial density. -/
theorem polar_radial_power_integral (n k : ℕ) (a : ℝ) :
    (∫ r : Ioi (0:ℝ), if (r:ℝ)≤a then (r:ℝ)^k else 0 ∂Measure.volumeIoiPow n) =
      (max 0 a)^(n+k+1)/(n+k+1:ℕ) := by
  let f : ℝ→ℝ := (Iic a).indicator (fun x => x^(n+k))
  have hh :
      (∫ r : Ioi (0:ℝ), if (r:ℝ)≤a then (r:ℝ)^k else 0 ∂Measure.volumeIoiPow n)
        = ∫ x in Ioi (0:ℝ), f x := by
    rw [Measure.volumeIoiPow]
    simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const _).real_toNNReal)]
    rw [← integral_subtype_comap measurableSet_Ioi f]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg x.2.le _)]
    change (x:ℝ)^n*(if (x:ℝ)≤a then (x:ℝ)^k else 0)=f x
    by_cases hx : (x:ℝ)≤a
    · simp [f,hx,← pow_add]
    · simp [f,hx]
  rw [hh]
  unfold f
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  by_cases ha : 0≤a
  · rw [max_eq_right ha, ← intervalIntegral.integral_of_le ha, integral_pow]
    norm_num [show n+k+1≠0 by omega]
  · have hA : a<0 := lt_of_not_ge ha
    rw [max_eq_left hA.le,zero_pow (by omega : n+k+1≠0),zero_div]
    have hs : Ioc (0:ℝ) a=∅ := Ioc_eq_empty_of_le hA.le
    rw [hs,setIntegral_empty]

#print axioms polar_radial_power_integral
end SharpVarianceLocal
