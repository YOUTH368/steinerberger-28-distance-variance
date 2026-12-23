/- SPDX-License-Identifier: MIT -/
import PlanarDiskSliceAntitone
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option warningAsError true
noncomputable section
open Set MeasureTheory Metric
namespace ConvexDistancePolar

/-- Cartesian-coordinate formula for the integrand of the planar disk
convolution. -/
theorem disk_norm_coordinate (r x y : ℝ) :
    ‖(r : ℂ) - Complex.measurableEquivRealProd.symm (x,y)‖ =
      Real.sqrt ((r-x)^2+y^2) := by
  rw [Complex.norm_def, Complex.measurableEquivRealProd_symm_apply]
  congr 1
  simp [Complex.normSq_apply, pow_two]

theorem disk_coord_mem (x y : ℝ) :
    Complex.measurableEquivRealProd.symm (x,y) ∈ closedBall (0:ℂ) 1 ↔ x^2+y^2 ≤ 1 := by
  rw [mem_closedBall, dist_zero_right, Complex.norm_def,
    Complex.measurableEquivRealProd_symm_apply]
  have h : Complex.normSq { re := x, im := y } = x^2+y^2 := by
    simp [Complex.normSq_apply, pow_two]
  rw [h]
  constructor
  · intro h
    nlinarith [Real.sq_sqrt (show 0 ≤ x^2+y^2 by positivity), Real.sqrt_nonneg (x^2+y^2)]
  · intro h
    simpa using Real.sqrt_le_sqrt h

/-- On each horizontal coordinate, the disk slice is an explicit closed
interval if |y| ≤ 1, and empty otherwise. -/
theorem disk_coord_slice (y : ℝ) :
    {x : ℝ | Complex.measurableEquivRealProd.symm (x,y) ∈ closedBall (0:ℂ) 1} =
      if y^2 ≤ 1 then Icc (-Real.sqrt (1-y^2)) (Real.sqrt (1-y^2)) else ∅ := by
  ext x
  rw [Set.mem_ofPred_eq, disk_coord_mem]
  split_ifs with hy
  · have hsq := Real.sq_sqrt (sub_nonneg.mpr hy)
    have hA := Real.sqrt_nonneg (1-y^2)
    constructor
    · intro hx
      constructor <;> nlinarith
    · intro hx
      have hx' : -Real.sqrt (1-y^2) ≤ x ∧ x ≤ Real.sqrt (1-y^2) := hx
      have hleft : 0 ≤ x + Real.sqrt (1-y^2) := by linarith [hx'.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx'.2) hleft]
  · simp only [mem_empty_iff_false, iff_false]
    intro h
    exact hy (by nlinarith [sq_nonneg x])

/-- Uniform disk convolution of a continuous radially decreasing profile
is decreasing along every positive radial axis (here the real axis). -/
theorem disk_convolution_antitone (k : ℝ → ℝ) (hk : Continuous k)
    (hm : AntitoneOn k (Ici 0)) :
    AntitoneOn (fun r : ℝ => ∫ z : ℂ in closedBall 0 1, k ‖(r : ℂ)-z‖) (Ici 0) := by
  let B : Set ℂ := closedBall 0 1
  let e := Complex.measurableEquivRealProd
  let K (r : ℝ) (z : ℂ) := B.indicator (fun z => k ‖(r:ℂ)-z‖) z
  let G (r : ℝ) (p : ℝ × ℝ) := K r (e.symm p)
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hK (r : ℝ) : Integrable (K r) volume := by
    apply IntegrableOn.integrable_indicator _ hB
    exact (hk.comp (by fun_prop)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hP : MeasurePreserving e.symm (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm e
  have hG (r : ℝ) : Integrable (G r) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hP.integrable_comp_of_integrable (hK r)
  have hF (r : ℝ) : (∫ z : ℂ in B, k ‖(r:ℂ)-z‖) =
      ∫ y : ℝ, ∫ x : ℝ, G r (x,y) := by
    rw [← integral_indicator hB]
    change (∫ z : ℂ, K r z) = _
    rw [← hP.integral_comp' (K r)]
    change (∫ p : ℝ × ℝ, G r p) = _
    rw [Measure.volume_eq_prod, integral_prod_symm _ (hG r)]
  have hSlice (r y : ℝ) :
      (∫ x : ℝ, G r (x,y)) =
        if y^2 ≤ 1 then
          ∫ x in (-Real.sqrt (1-y^2))..(Real.sqrt (1-y^2)),
            k (Real.sqrt ((r-x)^2+y^2))
        else 0 := by
    let A := {x : ℝ | e.symm (x,y) ∈ B}
    have hEq : (fun x : ℝ => G r (x,y)) =
      A.indicator (fun x : ℝ => k (Real.sqrt ((r-x)^2+y^2))) := by
      funext x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        change B.indicator (fun z : ℂ => k ‖(r:ℂ)-z‖) (e.symm (x,y)) = _
        have hxB : e.symm (x,y) ∈ B := hx
        rw [indicator_of_mem hxB, disk_norm_coordinate]
      · rw [indicator_of_notMem hx]
        change B.indicator (fun z : ℂ => k ‖(r:ℂ)-z‖) (e.symm (x,y)) = 0
        exact indicator_of_notMem (show e.symm (x,y) ∉ B from hx) _
    rw [hEq]
    have hA : A = if y^2 ≤ 1 then Icc (-Real.sqrt (1-y^2)) (Real.sqrt (1-y^2)) else ∅ :=
      disk_coord_slice y
    rw [hA]
    split_ifs with hy
    · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg (1-y^2)])]
    · simp
  intro r hr s hs hrs
  change (∫ z : ℂ in B, k ‖(s:ℂ)-z‖) ≤ ∫ z : ℂ in B, k ‖(r:ℂ)-z‖
  rw [hF s,hF r]
  apply integral_mono (hG s).integral_prod_right (hG r).integral_prod_right
  intro y
  change (∫ x : ℝ, G s (x,y)) ≤ (∫ x : ℝ, G r (x,y))
  rw [hSlice s y,hSlice r y]
  split_ifs with hy
  · exact planar_disk_slice_antitone k hk hm y (Real.sqrt (1-y^2)) (Real.sqrt_nonneg _) hr hs hrs
  · exact le_rfl

#print axioms disk_norm_coordinate
#print axioms disk_coord_mem
#print axioms disk_coord_slice
#print axioms disk_convolution_antitone
end ConvexDistancePolar
