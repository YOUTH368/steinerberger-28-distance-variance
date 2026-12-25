/- SPDX-License-Identifier: MIT -/
import SolidAngleProbabilityFraction
import Mathlib.MeasureTheory.Constructions.HaarToSphere
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology Pointwise
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Genuine missing directions on the unit-sphere subtype. -/
def missingSphereDirections (C:Set E) (h τ:ℝ) : Set (sphere (0:E) 1) :=
  {f | (1-τ*h)•(f:E)∉C}

omit [FiniteDimensional ℝ E] in
theorem measurableSet_missingSphereDirections {C:Set E} (hC:IsClosed C) (h τ:ℝ) :
    MeasurableSet (missingSphereDirections C h τ) := by
  have hF : Continuous (fun f:sphere (0:E) 1=> (1-τ*h)•(f:E)) :=
    continuous_const.smul continuous_subtype_val
  exact (hC.isOpen_compl.preimage hF).measurableSet

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The positive open radial cone over genuine sphere missing directions
is exactly the intersection of the actual closed unit-ball cone with the
open unit ball. This is an equality of sets, not an area approximation. -/
theorem open_rayCone_eq_sphere_sector (C:Set E) (h τ:ℝ) :
    Ioo (0:ℝ) 1 • ((↑) '' missingSphereDirections C h τ : Set E) =
      totalNegativeRayCone C h τ ∩ ball 0 1 := by
  ext x
  constructor
  · rintro ⟨t,ht,f,⟨g,hg,rfl⟩,rfl⟩
    have hgn : ‖(g:E)‖=1 := by simp
    have hNorm : ‖t•(g:E)‖=t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hgn,mul_one]
    have hDir : rayDirection (t•(g:E))=(g:E) := by
      rw [rayDirection_pos_smul _ _ ht.1]
      unfold rayDirection
      rw [hgn,inv_one,one_smul]
    have hBall : t•(g:E)∈ball (0:E) 1 := by rw [mem_ball,dist_zero_right,hNorm]; exact ht.2
    have hnon : t•(g:E)≠0 := norm_ne_zero_iff.mp (by rw [hNorm]; exact ht.1.ne')
    have hMiss : (1-τ*h)•rayDirection (t•(g:E))∉C := by
      rw [hDir]
      exact hg
    exact ⟨⟨ball_subset_closedBall hBall,hnon,hMiss⟩,hBall⟩
  · rintro ⟨⟨hx,hx0,hm⟩,hBall⟩
    have ht0 : 0<‖x‖ := norm_pos_iff.mpr hx0
    have ht1 : ‖x‖<1 := by simpa [mem_ball,dist_zero_right] using hBall
    let f : sphere (0:E) 1 := ⟨rayDirection x,by rw [mem_sphere,dist_zero_right]; exact rayDirection_norm_eq_one hx0⟩
    have hf : f∈missingSphereDirections C h τ := hm
    refine ⟨‖x‖,⟨ht0,ht1⟩,(f:E),⟨f,hf,rfl⟩,?_⟩
    change ‖x‖•rayDirection x=x
    unfold rayDirection
    rw [smul_smul,mul_inv_cancel₀ ht0.ne',one_smul]

/-- Closed versus open unit-ball radius makes no difference to Haar
sector volume, as the unit sphere has Haar measure zero. -/
theorem totalRayCone_volume_open_eq_closed (C:Set E) (h τ:ℝ) :
    (volume:Measure E) (totalNegativeRayCone C h τ ∩ ball 0 1) =
      (volume:Measure E) (totalNegativeRayCone C h τ) := by
  have hEq : totalNegativeRayCone C h τ ∩ ball 0 1 =
      totalNegativeRayCone C h τ \ sphere 0 1 := by
    ext x
    constructor
    · rintro ⟨hx,hb⟩
      refine ⟨hx,?_⟩
      rw [mem_sphere,dist_zero_right]
      rw [mem_ball,dist_zero_right] at hb
      exact hb.ne
    · rintro ⟨hx,hs⟩
      have hcl := hx.1
      rw [mem_closedBall,dist_zero_right] at hcl
      rw [mem_sphere,dist_zero_right] at hs
      exact ⟨hx,by rw [mem_ball,dist_zero_right]; exact lt_of_le_of_ne hcl hs⟩
  rw [hEq,measure_sdiff_null (Measure.addHaar_sphere_of_ne_zero volume (0:E) one_ne_zero)]

/-- The normalized Haar-induced sphere measure of genuine missing
directions is exactly their uniform unit-ball volume fraction.
This uses Mathlib's canonical Measure.toSphere, not an unproved
identification with geometrically defined surface area. -/
theorem canonicalSphereMissingFraction_eq_volumeFraction (C:Set E) (hC:IsClosed C)
    (hd:2≤Module.finrank ℝ E) (h τ:ℝ) :
    ((volume:Measure E).toSphere).real (missingSphereDirections C h τ)/
      ((volume:Measure E).toSphere).real univ =
      (volume:Measure E).real (totalNegativeRayCone C h τ)/
        (volume:Measure E).real (closedBall 0 1) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0<Module.finrank ℝ E)
  have hms := measurableSet_missingSphereDirections hC h τ
  have hV := Measure.toSphere_apply' (volume:Measure E) hms
  rw [open_rayCone_eq_sphere_sector,totalRayCone_volume_open_eq_closed] at hV
  rw [measureReal_def,hV,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    Measure.toSphere_real_apply_univ,←Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
  have hd0 : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hvol : 0<(volume:Measure E).real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  change ((Module.finrank ℝ E:ℝ)*(volume:Measure E).real (totalNegativeRayCone C h τ))/
    ((Module.finrank ℝ E:ℝ)*(volume:Measure E).real (closedBall 0 1))=_
  field_simp

end SharpMomentGeometry
#print axioms SharpMomentGeometry.measurableSet_missingSphereDirections
#print axioms SharpMomentGeometry.open_rayCone_eq_sphere_sector
#print axioms SharpMomentGeometry.totalRayCone_volume_open_eq_closed
#print axioms SharpMomentGeometry.canonicalSphereMissingFraction_eq_volumeFraction
