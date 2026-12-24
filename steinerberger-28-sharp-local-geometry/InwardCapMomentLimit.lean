import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Actual scalar integral after cap cross-section reduction.
This does not independently formalize the geometric cross-section formula. -/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace InwardCapMoment

noncomputable def scaledIntegral (p h : ℝ) : ℝ :=
  ∫ t : ℝ in (0:ℝ)..1, (2*t - h*t^2)^p

theorem unit_rpow_integral {p : ℝ} (hp : 0 < p) :
    (∫ t : ℝ in (0:ℝ)..1, t^p) = 1/(p+1) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < p))]
  rw [Real.one_rpow, Real.zero_rpow (by linarith : p+1 ≠ 0), sub_zero]

theorem unit_scaled_rpow_integral {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) :
    (∫ t : ℝ in (0:ℝ)..1, (a*t)^p) = a^p/(p+1) := by
  have hf : Continuous (fun t : ℝ => (a*t)^p) :=
    (Real.continuous_rpow_const hp.le).comp (continuous_const.mul continuous_id)
  have hg : Continuous (fun t : ℝ => a^p*t^p) :=
    continuous_const.mul (Real.continuous_rpow_const hp.le)
  have hEq : (∫ t : ℝ in (0:ℝ)..1, (a*t)^p) =
      ∫ t : ℝ in (0:ℝ)..1, a^p*t^p := by
    apply le_antisymm
    · apply intervalIntegral.integral_mono_on (by norm_num) (hf.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)
      intro t ht
      rw [Real.mul_rpow ha ht.1]
    · apply intervalIntegral.integral_mono_on (by norm_num) (hg.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)
      intro t ht
      rw [Real.mul_rpow ha ht.1]
  rw [hEq, intervalIntegral.integral_const_mul, unit_rpow_integral hp]
  ring

/-- Two-sided finite-h sandwich valid even for signed perturbations. -/
theorem scaledIntegral_sandwich {p h : ℝ} (hp : 0 < p) (hh : |h| ≤ 1) :
    (2-|h|)^p/(p+1) ≤ scaledIntegral p h ∧
    scaledIntegral p h ≤ (2+|h|)^p/(p+1) := by
  have ham : 0 ≤ 2-|h| := by linarith
  have hap : 0 ≤ 2+|h| := by positivity
  have hc : Continuous (fun t : ℝ => (2*t - h*t^2)^p) :=
    (Real.continuous_rpow_const hp.le).comp (by fun_prop)
  have hl : Continuous (fun t : ℝ => ((2-|h|)*t)^p) :=
    (Real.continuous_rpow_const hp.le).comp (by fun_prop)
  have hu : Continuous (fun t : ℝ => ((2+|h|)*t)^p) :=
    (Real.continuous_rpow_const hp.le).comp (by fun_prop)
  have hPt (t:ℝ) (ht : t ∈ Icc 0 1) :
      (2-|h|)*t ≤ 2*t-h*t^2 ∧ 2*t-h*t^2 ≤ (2+|h|)*t := by
    have hts : t^2 ≤ t := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h) (sq_nonneg t)
    have h2 := mul_le_mul_of_nonneg_right (neg_le_abs h) (sq_nonneg t)
    have h3 := mul_le_mul_of_nonneg_left hts (abs_nonneg h)
    constructor <;> linarith
  constructor
  · rw [← unit_scaled_rpow_integral hp ham]
    unfold scaledIntegral
    apply intervalIntegral.integral_mono_on (by norm_num) (hl.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro t ht
    exact Real.rpow_le_rpow (mul_nonneg ham ht.1) (hPt t ht).1 hp.le
  · rw [← unit_scaled_rpow_integral hp hap]
    unfold scaledIntegral
    apply intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
      (hu.intervalIntegrable _ _)
    intro t ht
    exact Real.rpow_le_rpow ((mul_nonneg ham ht.1).trans (hPt t ht).1) (hPt t ht).2 hp.le

/-- Actual limit through all real h, not only selected sequences. -/
theorem scaledIntegral_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (scaledIntegral p) (𝓝 0) (𝓝 (2^p/(p+1))) := by
  have hminus : Continuous (fun h : ℝ => (2-|h|)^p/(p+1)) :=
    ((Real.continuous_rpow_const hp.le).comp (continuous_const.sub continuous_abs)).div_const _
  have hplus : Continuous (fun h : ℝ => (2+|h|)^p/(p+1)) :=
    ((Real.continuous_rpow_const hp.le).comp (continuous_const.add continuous_abs)).div_const _
  have hl : Tendsto (fun h : ℝ => (2-|h|)^p/(p+1)) (𝓝 0) (𝓝 (2^p/(p+1))) := by
    have hi := hminus.continuousAt (x:=0)
    change Tendsto (fun h : ℝ => (2-|h|)^p/(p+1)) (𝓝 0)
      (𝓝 ((2-|(0:ℝ)|)^p/(p+1))) at hi
    rw [abs_zero,sub_zero] at hi
    exact hi
  have hu : Tendsto (fun h : ℝ => (2+|h|)^p/(p+1)) (𝓝 0) (𝓝 (2^p/(p+1))) := by
    have hi := hplus.continuousAt (x:=0)
    change Tendsto (fun h : ℝ => (2+|h|)^p/(p+1)) (𝓝 0)
      (𝓝 ((2+|(0:ℝ)|)^p/(p+1))) at hi
    rw [abs_zero,add_zero] at hi
    exact hi
  have hsmall : ∀ᶠ h : ℝ in 𝓝 0, |h| ≤ 1 := by
    filter_upwards [eventually_lt_nhds (show (0:ℝ)<1 by norm_num),
      eventually_gt_nhds (show (-1:ℝ)<0 by norm_num)] with h hi lo
    exact abs_le.mpr ⟨lo.le,hi.le⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · exact hsmall.mono fun h hh => (scaledIntegral_sandwich hp hh).1
  · exact hsmall.mono fun h hh => (scaledIntegral_sandwich hp hh).2

theorem inward_cap_dimension_tendsto (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun h : ℝ => ∫ t : ℝ in (0:ℝ)..1, (2*t-h*t^2)^(((d:ℝ)+1)/2))
      (𝓝 0) (𝓝 (2^(((d:ℝ)+1)/2)*2/((d:ℝ)+3))) := by
  let p : ℝ := ((d:ℝ)+1)/2
  have hp : 0 < p := by dsimp [p]; positivity
  have heq : 2^p/(p+1) = 2^p*2/((d:ℝ)+3) := by
    have hden : (d:ℝ)+3 ≠ 0 := by positivity
    have hden' : p+1 ≠ 0 := by positivity
    field_simp
    dsimp [p]
    ring
  change Tendsto (scaledIntegral p) (𝓝 0) (𝓝 (2^p*2/((d:ℝ)+3)))
  rw [←heq]
  exact scaledIntegral_tendsto hp

end InwardCapMoment

#print axioms InwardCapMoment.unit_rpow_integral
#print axioms InwardCapMoment.unit_scaled_rpow_integral
#print axioms InwardCapMoment.scaledIntegral_sandwich
#print axioms InwardCapMoment.scaledIntegral_tendsto
#print axioms InwardCapMoment.inward_cap_dimension_tendsto
