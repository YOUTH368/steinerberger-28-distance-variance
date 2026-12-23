/- SPDX-License-Identifier: MIT -/
import PlanarStarBodyCutoffMoments
import StarBodySquareDeficitUpperHalfScalar
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The upper-half angular two-bin bound in dimension two, in actual
normalized radial second moments and cross-multiplied form. -/
theorem planar_normalized_starBody_secondMoment_deficit_upper_half
    (hd : Module.finrank ℝ E = 2)
    (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K)
    (hstar : StarConvex ℝ 0 K) (hsub : K ⊆ closedBall (0:E) 1)
    (hvol : (volume : Measure E) K ≠ 0)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hV : (volume : Measure E) (closedBall (0:E) r) = (volume : Measure E) K)
    (hδhalf : (1/2:ℝ) ≤ (volume : Measure E).real (closedBall (0:E) r \ K) /
      (volume : Measure E).real (closedBall (0:E) r)) :
    let B := closedBall (0:E) r
    let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
    (∫ x : E, ‖x‖^2 ∂normalizedVolume B) * δ ≤
      (1-δ)*((∫ x : E, ‖x‖^2 ∂normalizedVolume K) -
        (∫ x : E, ‖x‖^2 ∂normalizedVolume B)) := by
  dsimp only
  let B := closedBall (0:E) r
  let η := (unitBallProb : Measure E)
  let σ := η.map rayDirection
  let ρ := starRayLength K
  let v := r^2
  let I := ∫ u, min (ρ u^2) v ∂σ
  let T := ∫ u, ρ u^4 ∂σ
  let _ : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map measurable_rayDirection.aemeasurable
  have hv : 0 < v := pow_pos hr _
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hρb (u : E) : ρ u ∈ Icc 0 1 := (starRayLength_mem K hK h0 u).1
  have hCutK : K = {x : E | ‖x‖ ≤ ρ (rayDirection x)} :=
    starRayLength_cutoff K hK h0 hstar hsub
  have hMassK := unitBall_cutoff_mass_dimTwo hd ρ hρ hρb
  change η.real {x : E | ‖x‖ ≤ ρ (rayDirection x)} = ∫ u, ρ u^2 ∂σ at hMassK
  rw [← hCutK] at hMassK
  have hMomK := unitBall_cutoff_secondMoment_dimTwo hd ρ hρ hρb
  change (∫ x : E in {x : E | ‖x‖ ≤ ρ (rayDirection x)}, ‖x‖^2 ∂η) = (1/2:ℝ)*T at hMomK
  rw [← hCutK] at hMomK
  have hCutB : B = {x : E | ‖x‖ ≤ (fun _ : E => r) (rayDirection x)} := by
    ext x
    simp [B,dist_zero_right]
  have hMassB := unitBall_cutoff_mass_dimTwo (E:=E) hd (fun _ => r)
    measurable_const (fun _ => ⟨hr.le,hr1⟩)
  change η.real {x : E | ‖x‖ ≤ (fun _ : E => r) (rayDirection x)} =
    ∫ _ : E, r^2 ∂σ at hMassB
  rw [← hCutB, integral_const] at hMassB
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hMassB
  change η.real B = v at hMassB
  have hMomB := unitBall_cutoff_secondMoment_dimTwo (E:=E) hd (fun _ => r)
    measurable_const (fun _ => ⟨hr.le,hr1⟩)
  change (∫ x : E in {x : E | ‖x‖ ≤ (fun _ : E => r) (rayDirection x)}, ‖x‖^2 ∂η) =
    (1/2:ℝ)*∫ _ : E, r^4 ∂σ at hMomB
  rw [← hCutB,integral_const] at hMomB
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hMomB
  have hBsub : B ⊆ closedBall (0:E) 1 := closedBall_subset_closedBall hr1
  have hηV : η K = η B := by
    change (unitBallProb : Measure E) K = (unitBallProb : Measure E) B
    rw [unitBallProb_apply_eq_relative_volume K hK.measurableSet hsub,
      unitBallProb_apply_eq_relative_volume B isClosed_closedBall.measurableSet hBsub,hV]
  have hηrealK : η.real K = v := by
    exact (congrArg ENNReal.toReal hηV).trans hMassB
  have hMean : (∫ u, ρ u^2 ∂σ) = v := hMassK.symm.trans hηrealK
  let ρI (u : E) := min (ρ u) r
  have hρI : Measurable ρI := hρ.min measurable_const
  have hρIb (u : E) : ρI u ∈ Icc 0 1 := ⟨le_min (hρb u).1 hr.le,
    (min_le_right _ _).trans hr1⟩
  have hCutI : B ∩ K = {x : E | ‖x‖ ≤ ρI (rayDirection x)} := by
    ext x
    change x ∈ B ∧ x ∈ K ↔ ‖x‖ ≤ min (ρ (rayDirection x)) r
    rw [hCutK]
    simp [B, dist_zero_right, and_comm]
  have hMassI := unitBall_cutoff_mass_dimTwo hd ρI hρI hρIb
  change η.real {x : E | ‖x‖ ≤ ρI (rayDirection x)} = ∫ u, ρI u^2 ∂σ at hMassI
  rw [← hCutI] at hMassI
  have hMinPow (u : E) : ρI u^2 = min (ρ u^2) v := by
    change (min (ρ u) r)^2 = min (ρ u^2) (r^2)
    by_cases h : ρ u ≤ r
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ (hρb u).1 h 2)]
    · have h' : r ≤ ρ u := le_of_not_ge h
      rw [min_eq_right h', min_eq_right (pow_le_pow_left₀ hr.le h' 2)]
  simp_rw [hMinPow] at hMassI
  change η.real (B ∩ K) = I at hMassI
  have hDiff := measureReal_inter_add_sdiff (μ:=η) (s:=B) hK.measurableSet
    (measure_ne_top η B)
  have hηdiff : η.real (B \ K) = v-I := by
    rw [hMassI,hMassB] at hDiff
    linarith
  let U := closedBall (0:E) 1
  have hUreal : 0 < (volume : Measure E).real U :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hBreal : 0 < (volume : Measure E).real B :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) hr).ne'
      measure_closedBall_lt_top.ne
  have hRel (S : Set E) (hS : MeasurableSet S) (hSU : S ⊆ U) :
      η.real S = (volume : Measure E).real S / (volume : Measure E).real U := by
    change (η S).toReal = _
    rw [show η S = _ from unitBallProb_apply_eq_relative_volume S hS hSU,
      ENNReal.toReal_div]
    rfl
  have hδ : ((volume : Measure E).real (B \ K) / (volume : Measure E).real B) =
      (v-I)/v := by
    have h1 := hRel (B \ K) (isClosed_closedBall.measurableSet.diff hK.measurableSet)
      (sdiff_subset.trans hBsub)
    have h2 := hRel B isClosed_closedBall.measurableSet hBsub
    rw [← hηdiff,← hMassB,h1,h2]
    field_simp [hUreal.ne',hBreal.ne']
  have hNormK : normalizedVolume K = (η K)⁻¹ • η.restrict K :=
    (unitBallProb_restrict_normalize K hK.measurableSet hsub hvol).2.symm
  have hNormB : normalizedVolume B = (η B)⁻¹ • η.restrict B :=
    (unitBallProb_restrict_normalize B isClosed_closedBall.measurableSet hBsub
      (hV.trans_ne hvol)).2.symm
  have hMK : (∫ x : E, ‖x‖^2 ∂normalizedVolume K) = v⁻¹*((1/2:ℝ)*T) := by
    rw [hNormK, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change (η.real K)⁻¹*(∫ x : E in K, ‖x‖^2 ∂η) = _
    rw [hηrealK,hMomK]
  have hMB : (∫ x : E, ‖x‖^2 ∂normalizedVolume B) = v/2 := by
    rw [hNormB, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change (η.real B)⁻¹*(∫ x : E in B, ‖x‖^2 ∂η) = _
    rw [hMassB,hMomB]
    dsimp [v]
    field_simp [hr.ne']
  have hs := bounded_square_moment_missing_upper_half σ (fun u => ρ u^2) (hρ.pow_const 2)
    (fun u => ⟨sq_nonneg _, pow_le_one₀ (hρb u).1 (hρb u).2⟩)
  dsimp only at hs
  rw [hMean] at hs
  change (1/2:ℝ) ≤ (volume : Measure E).real (B \ K)/(volume : Measure E).real B at hδhalf
  rw [hδ] at hδhalf
  have hvw : v ≤ 2*(v-I) := by
    have h := (le_div_iff₀ hv).mp hδhalf
    linarith
  have hs' := hs hv hvw
  have hPow (u : E) : (ρ u^2)^2 = ρ u^4 := by ring
  simp_rw [hPow] at hs'
  change v^2*(v-I) ≤ (v-(v-I))*(T-v^2) at hs'
  change (∫ x : E, ‖x‖^2 ∂normalizedVolume B) *
    ((volume : Measure E).real (B \ K) / (volume : Measure E).real B) ≤ _
  rw [hMB,hMK,hδ]
  apply (mul_le_mul_iff_left₀ (show 0 < 2*v^2 from by positivity)).mp
  field_simp [hv.ne']
  nlinarith only [hs']

#print axioms planar_normalized_starBody_secondMoment_deficit_upper_half
end ConvexDistancePolar
