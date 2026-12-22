/- SPDX-License-Identifier: MIT -/
import ShellHighDimCoefficient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LeftRight

set_option warningAsError true
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace VarianceRadialError
open ShellHighDimScalar

theorem volumeCoefficient_ball_limit :
    Tendsto volumeCoefficient (𝓝[>] (0:ℝ)) (𝓝 (7/16)) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hlog1 : Tendsto (fun x : ℝ => Real.log (x+1)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ha : Tendsto (fun x : ℝ => x+1) (𝓝[>] (0:ℝ)) (𝓝 1) := by simpa using hx.add_const 1
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp ha
    simpa [Function.comp_def] using h
  have hSqrt : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlogSqrt : Tendsto (fun x : ℝ => Real.log x * Real.sqrt x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      tendsto_log_mul_rpow_nhdsGT_zero (show 0 < (1/2:ℝ) by norm_num)
  have hL : Tendsto (fun x : ℝ => Real.log ((x+1)/x)*Real.sqrt x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (hlog1.mul hSqrt).sub hlogSqrt
    have he : (fun x : ℝ => Real.log (x+1)*Real.sqrt x-Real.log x*Real.sqrt x) =ᶠ[𝓝[>] (0:ℝ)]
        (fun x => Real.log ((x+1)/x)*Real.sqrt x) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with x hx
      have hp : 0 < x := hx
      rw [Real.log_div (by positivity : x+1 ≠ 0) hp.ne']
      ring
    simpa using h.congr' he
  have hLin : Tendsto (fun x : ℝ => x*Real.log ((x+1)/x)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := hL.mul hSqrt
    have he : (fun x : ℝ => Real.log ((x+1)/x)*Real.sqrt x*Real.sqrt x) =ᶠ[𝓝[>] (0:ℝ)]
        (fun x => x*Real.log ((x+1)/x)) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with x hx
      have hp : 0 < x := hx
      rw [mul_assoc, Real.mul_self_sqrt hp.le,mul_comm]
    simpa using h.congr' he
  have hSq : Tendsto (fun x : ℝ => x*Real.log ((x+1)/x)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := hL.pow 2
    have he : (fun x : ℝ => (Real.log ((x+1)/x)*Real.sqrt x)^2) =ᶠ[𝓝[>] (0:ℝ)]
        (fun x => x*Real.log ((x+1)/x)^2) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with x hx
      have hp : 0 < x := hx
      rw [mul_pow, Real.sq_sqrt hp.le,mul_comm]
    simpa using h.congr' he
  have hW := hSq.mul (hx.add_const 1)
  have hW' : Tendsto (fun x : ℝ => x*(x+1)*Real.log ((x+1)/x)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    convert hW using 1
    · funext x
      ring
    · norm_num
  have hTotal := ((hlog1.add hLin).sub hW').add_const (7/16)
  unfold volumeCoefficient
  simpa using hTotal

theorem actualHighDimCoefficient_ball_limit :
    Tendsto actualHighDimCoefficient (𝓝[>] (0:ℝ)) (𝓝 (7/16)) := by
  apply volumeCoefficient_ball_limit.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with x hx
  exact (actualHighDimCoefficient_eq_volume hx).symm

theorem actualHighDimCoefficient_lower {u : ℝ} (hu : 0 ≤ u) :
    Real.log (u+1)-2+7/16 ≤ actualHighDimCoefficient u := by
  have h1 := relativeLog_moment_bounds hu 1
  norm_num at h1
  have h2 := relativeLog_moment_bounds hu 2
  let J1 := ∫ v in u..u+1, relativeLog u v
  let J2 := ∫ v in u..u+1, relativeLog u v ^ 2
  have hJ1 : 0 ≤ J1 ∧ J1 ≤ 1 := h1
  have hJ2 : 0 ≤ J2 := h2.1
  change Real.log (u+1)-2+7/16 ≤ Real.log (u+1)+J2-J1^2-J1+7/16
  nlinarith [mul_nonneg hJ1.1 (sub_nonneg.mpr hJ1.2)]

theorem actualHighDimCoefficient_coercive :
    Tendsto actualHighDimCoefficient atTop atTop := by
  apply tendsto_atTop_mono' atTop (f₁ := fun u : ℝ => Real.log (u+1)-2+7/16)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu using actualHighDimCoefficient_lower hu
  · have h1 := tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id
    have h2 := Real.tendsto_log_atTop.comp h1
    exact tendsto_atTop_add_const_right atTop (7/16) (tendsto_atTop_add_const_right atTop (-2) h2)

#print axioms volumeCoefficient_ball_limit
#print axioms actualHighDimCoefficient_ball_limit
#print axioms actualHighDimCoefficient_lower
#print axioms actualHighDimCoefficient_coercive


theorem actualHighDimCoefficient_continuousOn :
    ContinuousOn actualHighDimCoefficient (Ici 0) := by
  have hV0 : volumeCoefficient 0 = 7/16 := by simp [volumeCoefficient]
  apply ContinuousOn.congr (f := volumeCoefficient)
  · intro u hu
    have hu0 : 0 ≤ u := hu
    rcases hu0.eq_or_lt with h | h
    · subst u
      rw [← continuousWithinAt_Ioi_iff_Ici]
      change Tendsto volumeCoefficient _ (𝓝 (volumeCoefficient 0))
      rw [hV0]
      exact volumeCoefficient_ball_limit
    · have hc : ContinuousAt volumeCoefficient u := by
        unfold volumeCoefficient
        fun_prop (disch := positivity)
      exact hc.continuousWithinAt
  · intro u hu
    have hu0 : 0 ≤ u := hu
    rcases hu0.eq_or_lt with h | h
    · subst u
      rw [actualHighDimCoefficient_ball,hV0]
    · exact actualHighDimCoefficient_eq_volume h

#print axioms actualHighDimCoefficient_continuousOn

end VarianceRadialError
