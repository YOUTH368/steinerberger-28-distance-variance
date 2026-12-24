/- SPDX-License-Identifier: MIT -/
import SharpAffineUnitNormalization
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace SharpMomentGeometry
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A unique positive equal-volume radius exists for every nonzero finite
Haar volume body, independently of center. -/
theorem actual_equal_volume_radius_exists_unique
    (K:Set E) (hK0:(volume:Measure E) K≠0) (hKfin:(volume:Measure E) K≠∞)
    (a:E) (hd:0<Module.finrank ℝ E) :
    ∃! r:ℝ, 0<r ∧ (volume:Measure E) (closedBall a r)=(volume:Measure E) K := by
  let d := Module.finrank ℝ E
  let C := closedBall (0:E) 1
  let V := (volume:Measure E).real K
  let W := (volume:Measure E).real C
  have hV : 0<V := ENNReal.toReal_pos hK0 hKfin
  have hW : 0<W := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hD0 : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  let r := (V/W)^((d:ℝ)⁻¹)
  have hr : 0<r := Real.rpow_pos_of_pos (div_pos hV hW) _
  have hrpow : r^d=V/W := Real.rpow_inv_natCast_pow (div_nonneg hV.le hW.le) hd.ne'
  have hBa : (volume:Measure E).real (closedBall a (1:ℝ))=W := by
    have hV := Measure.addHaar_real_closedBall' (volume:Measure E) a (show (0:ℝ)≤1 by norm_num)
    -- at radius 1 this only compares to radius 1 at zero, by translation
    simpa only [one_pow,one_mul,W,C] using hV
  have hVolR : (volume:Measure E).real (closedBall a r)=V := by
    rw [Measure.addHaar_real_closedBall' volume a hr.le,hrpow]
    change V/W*W=V
    field_simp
  have hVol : (volume:Measure E) (closedBall a r)=(volume:Measure E) K := by
    apply (ENNReal.toReal_eq_toReal_iff' measure_closedBall_lt_top.ne hKfin).mp
    exact hVolR
  refine ⟨r,⟨hr,hVol⟩,?_⟩
  rintro s ⟨hs,hsv⟩
  have hsR : (volume:Measure E).real (closedBall a s)=V := congrArg ENNReal.toReal hsv
  rw [Measure.addHaar_real_closedBall' volume a hs.le] at hsR
  change s^d*W=V at hsR
  have hsPow : s^d=r^d := by rw [hrpow,←hsR,mul_div_cancel_right₀ _ hW.ne']
  exact (pow_left_inj₀ hs.le hr.le hd.ne').mp hsPow

end SharpMomentGeometry
#print axioms SharpMomentGeometry.actual_equal_volume_radius_exists_unique
