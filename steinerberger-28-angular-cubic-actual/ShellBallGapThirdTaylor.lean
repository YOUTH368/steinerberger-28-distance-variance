/- SPDX-License-Identifier: MIT -/
import ShellGlobalThirdVariance
import ShellThirdGlobalOptimal
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology
open ShellHighDimScalar
namespace VarianceRadialError

/-- Difference between the centered, unit-volume ball variance and the
globally minimized unit-volume shell variance, to third order. -/
theorem shell_ball_inf_gap_third_taylor {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    ∃ K>0,∀ᶠ n : ℕ in atTop,
      let t : ℝ := 1/((n:ℝ)+1)
      |actualShellVariance n 0-shellVarianceInf n-
        (t^2*(7/16-(r^2-Real.log (2*Real.sinh r)-5/16))+
         t^3*(-313/64-thirdCoefficientClosed r))| ≤ K*t^4 := by
  obtain ⟨K1,hK1,N,hBall⟩ := shell_ball_variance_third_taylor
  obtain ⟨K2,hK2,hInf⟩ := shell_variance_inf_third_taylor hr hroot
  refine ⟨K1+K2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,hInf] with n hn hI
  have hB := hBall n hn
  dsimp only at hB hI ⊢
  let t : ℝ := 1/((n:ℝ)+1)
  let B := t/2+7*t^2/16-313*t^3/64
  let I := t/2+t^2*(r^2-Real.log (2*Real.sinh r)-5/16)+t^3*thirdCoefficientClosed r
  change |actualShellVariance n 0-B| ≤ K1*t^4 at hB
  change |shellVarianceInf n-I| ≤ K2*t^4 at hI
  change |actualShellVariance n 0-shellVarianceInf n-
    (t^2*(7/16-(r^2-Real.log (2*Real.sinh r)-5/16))+
     t^3*(-313/64-thirdCoefficientClosed r))| ≤ (K1+K2)*t^4
  have he : actualShellVariance n 0-shellVarianceInf n-
    (t^2*(7/16-(r^2-Real.log (2*Real.sinh r)-5/16))+
     t^3*(-313/64-thirdCoefficientClosed r))=
      (actualShellVariance n 0-B)-(shellVarianceInf n-I) := by dsimp [B,I]; ring
  rw [he]
  calc
    _  ≤  |actualShellVariance n 0-B|+|shellVarianceInf n-I| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (actualShellVariance n 0-B) (-(shellVarianceInf n-I))
    _  ≤  K1*t^4+K2*t^4 := add_le_add hB hI
    _ = _ := by ring

#print axioms shell_ball_inf_gap_third_taylor
end VarianceRadialError
