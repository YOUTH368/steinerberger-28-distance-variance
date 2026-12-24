/- SPDX-License-Identifier: MIT -/
import ConeCalibrationProfileRigidity
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped Interval

namespace OutwardTopGraph

/-- The exact scalar sharp integral bound on a physical normalized radius
interval [0,T], where T²/2 equals the calibrated coefficient parameter.
No geometry or polar integration used in this rescaling lemma. -/
theorem radial_calibration_bound (k : ℕ) (Z : ℝ→ℝ) {T:ℝ}
    (hT : 0<T) (hcal : T^2/2 = ConeCalibration.b ((k:ℝ)+1))
    (hZ : ConcaveOn ℝ (Icc 0 T) Z) (cZ : ContinuousOn Z (Icc 0 T)) (hZ0 : Z 0=1) :
    (8 / (((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5))) * T^(k+1) ≤
      ∫ t : ℝ in (0:ℝ)..T, (Z t+t^2/2)^2*t^k := by
  let W := fun x:ℝ => Z (T*x)
  have hmaps : MapsTo (fun x:ℝ => T*x) (Icc 0 1) (Icc 0 T) := by
    intro x hx
    exact ⟨mul_nonneg hT.le hx.1, by simpa using mul_le_mul_of_nonneg_left hx.2 hT.le⟩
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
  have hcalibrated := ConeCalibration.concave_profile_sharp_bound k W hW hW0 cW
  let f := fun t:ℝ => (Z t+t^2/2)^2*t^k
  have hsub := intervalIntegral.smul_integral_comp_mul_left
      (a:=(0:ℝ)) (b:=(1:ℝ)) f T
  simp only [mul_zero,mul_one,smul_eq_mul] at hsub
  have hEq (t:ℝ) : f (T*t) =
      T^k*((W t + ConeCalibration.b ((k:ℝ)+1)*t^2)^2*t^k) := by
    unfold f W
    rw [show (T*t)^2/2 = ConeCalibration.b ((k:ℝ)+1)*t^2 by
      calc
        _ = (T^2/2)*t^2 := by ring
        _ = _ := by rw [hcal],
      mul_pow]
    ring
  simp_rw [hEq] at hsub
  rw [intervalIntegral.integral_const_mul] at hsub
  change _ ≤ ∫ t : ℝ in (0:ℝ)..T, f t
  let I := ∫ x : ℝ in (0:ℝ)..1, (W x + ConeCalibration.b ((k:ℝ)+1)*x^2)^2*x^k
  have hbound := mul_le_mul_of_nonneg_right hcalibrated (pow_nonneg hT.le (k+1))
  calc
    _ ≤ I*T^(k+1) := hbound
    _ = T*(T^k*I) := by rw [pow_succ]; ring
    _ = _ := hsub

end OutwardTopGraph
#print axioms OutwardTopGraph.radial_calibration_bound
