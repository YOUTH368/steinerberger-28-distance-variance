/- SPDX-License-Identifier: MIT -/
-- DRAFT until strict replay of all imported native sources and this file.
import MiddleEvenErrors
import ScalarD8Grouped

set_option warningAsError true
noncomputable section
open Set

namespace VarianceShellSeries
open VarianceRadialSeries

/-- The generic angular recurrence specializes exactly to the already
certified rational recurrence in dimension six. -/
theorem coef_six_eq (j : ℕ) : MiddleZ.coef 6 j = VarianceDSix.angularCoeffSix j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [MiddleZ.coef,VarianceDSix.angularCoeffSix,ih]
    have h1 : (j:ℚ)+1 ≠ 0 := by positivity
    have h2 : 2*(j:ℚ)+6 ≠ 0 := by positivity
    have h3 : 12+4*(j:ℚ) ≠ 0 := by positivity
    norm_num; field_simp [h1,h2,h3]; ring

/-- The identical specialization in dimension eight. -/
theorem coef_eight_eq (j : ℕ) : MiddleZ.coef 8 j = VarianceDEight.angularCoeffEight j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [MiddleZ.coef,VarianceDEight.angularCoeffEight,ih]
    have h1 : (j:ℚ)+1 ≠ 0 := by positivity
    have h2 : 2*(j:ℚ)+8 ≠ 0 := by positivity
    have h3 : 16+4*(j:ℚ) ≠ 0 := by positivity
    norm_num; field_simp [h1,h2,h3]; ring

theorem evenC_six_eq : evenC 6 = VarianceDSix.sixC := by
  funext j
  exact congrArg (fun x : ℚ => (x:ℝ)) (coef_six_eq j)

theorem evenC_eight_eq : evenC 8 = VarianceDEight.eightC := by
  funext j
  exact congrArg (fun x : ℚ => (x:ℝ)) (coef_eight_eq j)

theorem six_seriesW_eq : seriesW 6 (evenC 6) = VarianceDSix.seriesW := by
  funext t
  unfold VarianceRadialSeries.seriesW VarianceDSix.seriesW
  apply tsum_congr
  intro j
  rw [evenC_six_eq]
  norm_num [VarianceRadialSeries.radialWTerm,VarianceDSix.radialWTerm,Nat.cast_add,Nat.cast_mul]

theorem eight_seriesW_eq : seriesW 8 (evenC 8) = VarianceDEight.seriesW := by
  funext t
  unfold VarianceRadialSeries.seriesW VarianceDEight.seriesW
  apply tsum_congr
  intro j
  rw [evenC_eight_eq]
  norm_num [VarianceRadialSeries.radialWTerm,VarianceDEight.radialWTerm,Nat.cast_add,Nat.cast_mul]

/-- The specialized scalar proofs define the radial J with the opposite
sign to the generic formulation. This equality records that sign explicitly. -/
theorem six_seriesJ_eq : seriesJ 6 (evenC 6) = fun t => -VarianceDSix.seriesJ t := by
  funext t
  unfold seriesJ VarianceDSix.seriesJ
  rw [← tsum_neg]
  apply tsum_congr
  intro j
  rw [evenC_six_eq]
  norm_num [radialJTerm,VarianceDSix.radialJTerm]; ring

theorem eight_seriesJ_eq : seriesJ 8 (evenC 8) = fun t => -VarianceDEight.seriesJ t := by
  funext t
  unfold seriesJ VarianceDEight.seriesJ
  rw [← tsum_neg]
  apply tsum_congr
  intro j
  rw [evenC_eight_eq]
  norm_num [radialJTerm,VarianceDEight.radialJTerm]; ring

/-- Actual infinite-series generic stationarity equals the exact low-even
specialized stationarity function, not merely a finite truncation. -/
theorem actualEvenStation_six_eq :
    actualEvenStation 6 = VarianceDSix.stationF VarianceDSix.seriesW VarianceDSix.seriesJ := by
  funext t
  unfold actualEvenStation
  rw [six_seriesW_eq,six_seriesJ_eq]
  unfold stationShell shellBase shellQ VarianceDSix.stationF VarianceDSix.stationBase
  norm_num; ring

theorem actualEvenStation_eight_eq :
    actualEvenStation 8 = VarianceDEight.stationF VarianceDEight.seriesW VarianceDEight.seriesJ := by
  funext t
  unfold actualEvenStation
  rw [eight_seriesW_eq,eight_seriesJ_eq]
  unfold stationShell shellBase shellQ VarianceDEight.stationF VarianceDEight.stationBase
  norm_num; ring

theorem six_actual_station_root :
    ∃! t : ℝ, t ∈ Icc (0:ℝ) (3/4) ∧ actualEvenStation 6 t = 0 := by
  rw [actualEvenStation_six_eq]
  exact VarianceDSix.six_station_root

theorem eight_actual_station_root :
    ∃! t : ℝ, t ∈ Icc (0:ℝ) (17/20) ∧ actualEvenStation 8 t = 0 := by
  rw [actualEvenStation_eight_eq]
  exact VarianceDEight.eight_station_root

/-- The exact specialized recurrence gives absolute summability, which is
the differentiability hypothesis in the generic actual station theorem. -/
theorem six_evenC_abs_summable : Summable (fun j => |evenC 6 j|) := by
  rw [evenC_six_eq]
  exact VarianceDSix.sixC_abs_summable

theorem eight_evenC_abs_summable : Summable (fun j => |evenC 8 j|) := by
  rw [evenC_eight_eq]
  exact VarianceDEight.eightC_abs_summable

#print axioms coef_six_eq
#print axioms coef_eight_eq
#print axioms six_seriesW_eq
#print axioms eight_seriesW_eq
#print axioms six_seriesJ_eq
#print axioms eight_seriesJ_eq
#print axioms actualEvenStation_six_eq
#print axioms actualEvenStation_eight_eq
#print axioms six_actual_station_root
#print axioms eight_actual_station_root
#print axioms six_evenC_abs_summable
#print axioms eight_evenC_abs_summable
end VarianceShellSeries
