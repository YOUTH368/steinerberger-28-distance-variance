/- SPDX-License-Identifier: MIT -/
import ShellFourthRootInterval
set_option warningAsError true
noncomputable section
namespace ShellHighDimScalar

/-- Exact conversion of the positive critical log-ratio to its
inner-volume parameter. -/
theorem volumeParameter_at_root {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    volumeParameter r=(3/2-r)/(2*r) := by
  let e := Real.exp r
  have he : 0<e := Real.exp_pos _
  have hs : 0<Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hE : Real.exp (2*r)=e^2 := by dsimp [e]; rw [pow_two,←Real.exp_add]; congr 1; ring
  have hEpos : 0<e^2-1 := by rw [←hE]; exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hh : r*Real.cosh r=(3/2)*Real.sinh r := by
    unfold zcoth at hroot
    exact (div_eq_iff hs.ne').mp hroot
  rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg] at hh
  change r*((e+e⁻¹)/2)=(3/2)*((e-e⁻¹)/2) at hh
  field_simp [he.ne'] at hh
  unfold volumeParameter
  rw [hE]
  field_simp [hEpos.ne',hr.ne']
  nlinarith only [hh]

/-- Certified rational enclosure of the limiting positive-hole volume. -/
theorem volumeParameter_root_interval {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    (8234/100000:ℝ)<volumeParameter r ∧ volumeParameter r<8239/100000 := by
  obtain ⟨hl,hu⟩ := zcoth_root_interval hr hroot
  rw [volumeParameter_at_root hr hroot]
  constructor
  · apply (lt_div_iff₀ (show 0<2*r by positivity)).mpr
    linarith
  · apply (div_lt_iff₀ (show 0<2*r by positivity)).mpr
    linarith

#print axioms volumeParameter_at_root
#print axioms volumeParameter_root_interval
end ShellHighDimScalar
