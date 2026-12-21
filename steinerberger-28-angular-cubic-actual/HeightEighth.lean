/- SPDX-License-Identifier: MIT -/
import HeightEven

set_option warningAsError true
noncomputable section
open MeasureTheory
namespace SphereEvenMoment

theorem normalized_eight {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : c * weighted n 0 = 1) :
    c * weighted n 8 = 105/((n+1:ℝ)*(n+3)*(n+5)*(n+7)) := by
  have h := weighted_recurrence hn 6
  norm_num at h
  have h' := congrArg (fun z : ℝ => c * z) h
  have h6 := (normalized_two_four_six hn hc).2.2
  have he : (c * weighted n 8)*(n+7:ℝ) = 105/((n+1:ℝ)*(n+3)*(n+5)) := by
    rw [show (105:ℝ)/((n+1)*(n+3)*(n+5)) =
       7*(15/((n+1)*(n+3)*(n+5))) by ring, ← h6]
    nlinarith only [h']
  apply (eq_div_iff (by positivity : (n+1:ℝ)*(n+3)*(n+5)*(n+7) ≠ 0)).2
  calc
    _ = ((c * weighted n 8)*(n+7:ℝ))*((n+1:ℝ)*(n+3)*(n+5)) := by ring
    _ = 105 := by rw [he]; field_simp

#print axioms normalized_eight
end SphereEvenMoment
