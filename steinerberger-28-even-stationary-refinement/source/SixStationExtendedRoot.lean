/- SPDX-License-Identifier: MIT -/
import ScalarD6Grouped

set_option warningAsError true
noncomputable section
open Set
namespace VarianceDSix
open Stein28Even

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
/-- Exact rational mesh for the existing degree-92 station polynomial on the
additional ratio interval. The rational lower bound has margin 1/100. -/
theorem six_horner_certificate_extension :
    meshCert sixF (3/4) (4/5) (1/100) 3 = true := by
  decide +kernel

/-- The existing all-[0,1] W/J error envelope gives the sharp station error
on the entire interval, not just the previously used [0,3/4]. -/
theorem six_series_horner_approx_sharp_full {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |stationF seriesW seriesJ t-hornerEval sixF t|≤1/100000 := by
  obtain ⟨hW,hWT,_,hJT,_,hWTail,hJTail,_⟩ := series_trunc_envelopes ht.1 ht.2
  rw [horner_station_eq]
  exact six_station_approx_real_sharp _ _ _ _ ht.1 ht.2 hW hWT hJT hWTail hJTail

/-- Actual infinite-series station is strictly positive throughout the extra
closed interval. No numerical floating-point or derivative hypothesis. -/
theorem six_actual_station_positive_extension {t : ℝ}
    (ht : t ∈ Icc (3/4:ℝ) (4/5)) :
    0 < stationF seriesW seriesJ t := by
  have hP := meshCert_sound 3 sixF (3/4) (4/5) (1/100) (by norm_num)
    (by norm_num) six_horner_certificate_extension t (by simpa using ht)
  have hA := abs_le.mp (six_series_horner_approx_sharp_full
    (show t ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.1],by linarith [ht.2]⟩))
  norm_num at hP
  linarith only [hP,hA.1]

/-- Unique actual d=6 station on [0,4/5], using unchanged unique root below
3/4 and strict positivity of the entire newly certified interval. -/
theorem six_station_root_extended :
    ∃! t : ℝ, t ∈ Icc (0:ℝ) (4/5) ∧ stationF seriesW seriesJ t = 0 := by
  obtain ⟨r,hr,hu⟩ := six_station_root
  refine ⟨r,⟨⟨hr.1.1,hr.1.2.trans (by norm_num)⟩,hr.2⟩,?_⟩
  intro t ht
  by_cases h : t ≤ 3/4
  · exact hu t ⟨⟨ht.1.1,h⟩,ht.2⟩
  · exact False.elim ((six_actual_station_positive_extension
      ⟨(le_of_not_ge h),ht.1.2⟩).ne' ht.2)

#print axioms six_horner_certificate_extension
#print axioms six_series_horner_approx_sharp_full
#print axioms six_actual_station_positive_extension
#print axioms six_station_root_extended
end VarianceDSix
