/- SPDX-License-Identifier: MIT -/
import ShellHighDimCoefficient
import ShellFourthRootScalar
set_option warningAsError true
noncomputable section
open ShellHighDimScalar ShellVarianceFourth
namespace VarianceRadialError

/-- The fourth coefficient evaluated at the unique positive second-order
minimizing log-radius ratio. This is an exact algebraic identity, not an
assertion of a fourth-order variance remainder. -/
theorem unscaledFourthCoeff_at_root {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    let u := volumeParameter r
    let H := Real.log (2*Real.sinh r)
    unscaled4 (∫ v in u..u+1, relativeLog u v)
      (∫ v in u..u+1, relativeLog u v^2)
      (∫ v in u..u+1, relativeLog u v^3) (∫ v in u..u+1,relativeLog u v^4) (Real.log (u+1)) =
      -(2/3)*H^3+(2*r^2-5/8)*H^2+(15*r^2/2-455/32)*H+11*r^4/24+289*r^2/32-16363/1024 := by
  simpa only [ShellFourthRootScalar.rootLog,relativeLog] using
    ShellFourthRootScalar.unscaledFourthCoeff_at_root hr hroot

#print axioms unscaledFourthCoeff_at_root
end VarianceRadialError
