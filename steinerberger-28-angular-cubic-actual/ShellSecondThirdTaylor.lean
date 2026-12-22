/- SPDX-License-Identifier: MIT -/
import ShellMeanThirdTaylor
import ShellActualResidualLipschitz
set_option warningAsError true
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
open ShellMeanWindow ShellMeanRadialDerivative
namespace VarianceRadialError

/-- Actual normalized squared-distance third-order Taylor polynomial on any
positive-lower-bounded shell-parameter family. -/
theorem shell_normalized_actual_second_third_taylor {n : ℕ} {ε u : ℝ}
    (hε : 0<ε) (hu : ε≤u) (hd : 2/ε≤(n:ℝ)+1) :
    let t : ℝ := 1/((n:ℝ)+1)
    let J1 := ∫ v in u..u+1,relativeLog u v
    let J2 := ∫ v in u..u+1,relativeLog u v^2
    let J3 := ∫ v in u..u+1,relativeLog u v^3
    let μ := volumeShellMeasure (Space n) u (u+1)
    |(∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*(radius n (u+1))^2) -
      (1-2*t*J1+2*t^2*J2-(4/3)*t^3*J3)|≤48*(1/ε)^4*t^4 := by
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  let B := 1/ε
  let L := shiftedLog u
  have ht : 0<t := by dsimp [t]; positivity
  have hu0 := hε.trans_le hu
  have hB : 0<B := by dsimp [B]; positivity
  have hi1 : Integrable L unitWindow := by simpa [L] using unitWindow_shiftedLog_integrable hu0 1
  have hi2 : Integrable (fun w => L w^2) unitWindow := unitWindow_shiftedLog_integrable hu0 2
  have hi3 : Integrable (fun w => L w^3) unitWindow := unitWindow_shiftedLog_integrable hu0 3
  let P (w : ℝ) := 1-2*t*L w+2*t^2*L w^2-(4/3)*t^3*L w^3
  let E (w : ℝ) := Real.exp (-(2*(t*L w)))
  have hiP : Integrable P unitWindow :=
    (((integrable_const _).sub (hi1.const_mul _)).add (hi2.const_mul _)).sub (hi3.const_mul _)
  have hPval : (∫ w, P w ∂unitWindow) =
      1-2*t*(∫ v in u..u+1,relativeLog u v)+
        2*t^2*(∫ v in u..u+1,relativeLog u v^2)-
        (4/3)*t^3*(∫ v in u..u+1,relativeLog u v^3) := by
    unfold P
    erw [integral_sub (((integrable_const _).sub (hi1.const_mul _)).add (hi2.const_mul _)) (hi3.const_mul _),
      integral_add ((integrable_const _).sub (hi1.const_mul _)) (hi2.const_mul _),
      integral_sub (integrable_const _) (hi1.const_mul _),
      integral_const,integral_const_mul,integral_const_mul,integral_const_mul]
    have hM1 : ∫ w,L w ∂unitWindow = ∫ v in u..u+1,relativeLog u v := by
      simpa [L] using unitWindow_shiftedLog_moment u 1
    have hM2 : ∫ w,L w^2 ∂unitWindow = ∫ v in u..u+1,relativeLog u v^2 :=
      unitWindow_shiftedLog_moment u 2
    have hM3 : ∫ w,L w^3 ∂unitWindow = ∫ v in u..u+1,relativeLog u v^3 :=
      unitWindow_shiftedLog_moment u 3
    rw [hM1,hM2,hM3]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have hEmeas : Measurable E := by unfold E L shiftedLog relativeLog; fun_prop
  have hiE : Integrable E unitWindow := by
    apply (integrable_const (1:ℝ)).mono' hEmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
    have hL := shiftedLog_box hε hu (show w∈Icc 0 1 from ⟨hw.1.le,by simpa using hw.2⟩)
    unfold E
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hL0 : 0≤L w := hL.1
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [normalizedSecondMoment_eq_unitWindow hu0.le,← hPval]
  change |(∫ w,E w ∂unitWindow)-(∫ w,P w ∂unitWindow)|≤48*B^4*t^4
  rw [← integral_sub hiE hiP]
  have hPt : ∀ᵐ w ∂unitWindow, ‖E w-P w‖≤48*B^4*t^4 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s:=Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
    have hL := shiftedLog_box hε hu (show w∈Icc 0 1 from ⟨hw.1.le,by simpa using hw.2⟩)
    have hL0 : 0≤L w := hL.1
    have hLB : L w≤B := hL.2
    have h1 : 2*t*B≤1 := by
      dsimp [t,B]
      have hd0 : (0:ℝ)<(n:ℝ)+1 := by positivity
      have hd' := (div_le_iff₀ hε).mp hd
      rw [show 2 * (1 / ((n:ℝ)+1)) * (1 / ε) = 2 / (((n:ℝ)+1)*ε) by field_simp]
      exact (div_le_iff₀ (mul_pos hd0 hε)).mpr (by simpa using hd')
    have h2 : 2*t*L w≤2*t*B := by gcongr
    have hx : |-(2*(t*L w))|≤1 := by
      rw [abs_neg,abs_of_nonneg (by positivity)]
      linarith
    have hTaylor := ShellMeanThird.exp_cubic_error hx
    have heq : 1+(-(2*(t*L w)))+ (-(2*(t*L w)))^2/2+ (-(2*(t*L w)))^3/6=P w := by unfold P; ring
    rw [heq] at hTaylor
    rw [Real.norm_eq_abs]
    calc
      _ ≤ 3*(-(2*(t*L w)))^4 := hTaylor
      _ = 48*(L w)^4*t^4 := by ring
      _ ≤ _ := by gcongr
  have h := norm_integral_le_of_norm_le_const hPt
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using h

#print axioms shell_normalized_actual_second_third_taylor
end VarianceRadialError
