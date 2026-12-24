/- SPDX-License-Identifier: MIT -/
import OutwardRadialCalibration
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped Interval

namespace OutwardTopGraph

/-- Exact one-dimensional weighted dilation. -/
theorem interval_weighted_dilation (k : ℕ) (F : ℝ→ℝ) {T:ℝ} :
    (∫ t : ℝ in (0:ℝ)..T, F t*t^k) =
      T^(k+1)*(∫ x : ℝ in (0:ℝ)..1, F (T*x)*x^k) := by
  let f : ℝ→ℝ := fun t => F t*t^k
  have hsub := intervalIntegral.smul_integral_comp_mul_left
      (a:=(0:ℝ)) (b:=(1:ℝ)) f T
  simp only [mul_zero,mul_one,smul_eq_mul] at hsub
  have heq (x:ℝ) : f (T*x)=T^k*(F (T*x)*x^k) := by unfold f; rw [mul_pow]; ring
  simp_rw [heq] at hsub
  rw [intervalIntegral.integral_const_mul] at hsub
  change (∫ t : ℝ in (0:ℝ)..T,f t) = _
  rw [←hsub]
  rw [pow_succ]
  ring

/-- Sharp actual scalar ray lower bound retains the squared deviation from
the calibrated affine profile, after rescaling to radius T. -/
theorem radial_calibration_residual_bound (k : ℕ) (Z : ℝ→ℝ) {T:ℝ}
    (hT:0<T) (hcal:T^2/2=ConeCalibration.b ((k:ℝ)+1))
    (hZ:ConcaveOn ℝ (Icc 0 T) Z) (cZ:ContinuousOn Z (Icc 0 T)) (hZ0:Z 0=1) :
    (8/(((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5)))*T^(k+1) +
    (∫ t : ℝ in (0:ℝ)..T, (Z t-(1-(1+ConeCalibration.b ((k:ℝ)+1))*(t/T)))^2*t^k) ≤
      ∫ t : ℝ in (0:ℝ)..T, (Z t+t^2/2)^2*t^k := by
  let W := fun x:ℝ => Z (T*x)
  have hmaps : MapsTo (fun x:ℝ => T*x) (Icc 0 1) (Icc 0 T) := by
    intro x hx
    exact ⟨mul_nonneg hT.le hx.1,by simpa using mul_le_mul_of_nonneg_left hx.2 hT.le⟩
  have hW : ConcaveOn ℝ (Icc 0 1) W := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have h := hZ.2 (hmaps hx) (hmaps hy) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    dsimp [W]
    rw [show T*(a*x+b*y)=a*(T*x)+b*(T*y) by ring]
    exact h
  have cW : ContinuousOn W (Icc 0 1) := cZ.comp (by fun_prop) hmaps
  have hW0 : W 0=1 := by simp [W,hZ0]
  have hRes := ConeCalibration.concave_profile_residual_bound k W hW hW0 cW
  let f := fun t:ℝ => (Z t+t^2/2)^2
  let r := fun t:ℝ => (Z t-(1-(1+ConeCalibration.b ((k:ℝ)+1))*(t/T)))^2
  have hF := interval_weighted_dilation k f (T:=T)
  have hR := interval_weighted_dilation k r (T:=T)
  have hfEq (x:ℝ) : f (T*x)=(W x+ConeCalibration.b ((k:ℝ)+1)*x^2)^2 := by
    unfold f W
    rw [show (T*x)^2/2 = ConeCalibration.b ((k:ℝ)+1)*x^2 by
      calc
        _ = (T^2/2)*x^2 := by ring
        _ = _ := by rw [hcal] ]
  have hrEq (x:ℝ) : r (T*x)=(W x-(1-(1+ConeCalibration.b ((k:ℝ)+1))*x))^2 := by
    unfold r W
    rw [mul_div_cancel_left₀ x hT.ne']
  simp_rw [hfEq] at hF
  simp_rw [hrEq] at hR
  change _+(∫ t:ℝ in (0:ℝ)..T,r t*t^k) ≤ ∫ t:ℝ in (0:ℝ)..T,f t*t^k
  rw [hF,hR]
  have hh := mul_le_mul_of_nonneg_right hRes (pow_nonneg hT.le (k+1))
  linarith only [hh]

end OutwardTopGraph
#print axioms OutwardTopGraph.interval_weighted_dilation
#print axioms OutwardTopGraph.radial_calibration_residual_bound
