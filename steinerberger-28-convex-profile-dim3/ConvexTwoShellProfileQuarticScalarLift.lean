/- SPDX-License-Identifier: MIT -/
import ConvexTwoShellProfileIndependent
import ConvexTwoShellQuarticScalar
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar

/-- The fourth-order truncation of the exact radial two-shell profile,
with nonnegative quadratic and quartic coefficients for d ≥ 2. -/
theorem twoShellProfile_quartic_lower {d δ : ℝ} (hd : 2 ≤ d)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (2*(d+2)/d^2)*δ^2 + ((d+2)*(d-2)*(d-1)/(3*d^4))*δ^4 ≤
      ConvexDistancePolarProfileRaw.twoShellProfile d δ := by
  have hd0 : 0 < d := by linarith
  have ha1 : 1 < 1+2/d := lt_add_of_pos_right 1 (div_pos (by norm_num) hd0)
  have ha2 : 1+2/d ≤ 2 := by
    have h : 2/d ≤ 1 := (div_le_one hd0).mpr hd
    linarith
  have h := ConvexTwoShellScalar.two_shell_scalar_quartic ha1 ha2 hδ0 hδ1
  unfold ConvexDistancePolarProfileRaw.twoShellProfile
  calc
    _ = (1+2/d)*(1+2/d-1)*δ^2 +
          (1+2/d)*(1+2/d-1)*(1+2/d-2)*(1+2/d-3)*δ^4/12 := by
      field_simp [hd0.ne']
      ring
    _ ≤ _ := h

#print axioms twoShellProfile_quartic_lower
end ConvexDistancePolar
