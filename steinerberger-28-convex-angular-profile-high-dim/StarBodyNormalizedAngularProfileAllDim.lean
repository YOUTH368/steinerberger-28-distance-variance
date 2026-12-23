/- SPDX-License-Identifier: MIT -/
import StarBodyCutoffMomentsAllDim
import StarBodyRpowAngularProfile
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unified angular quadratic and upper-range moment profile for a star body in every dimension at least two. -/
theorem normalized_starBody_secondMoment_angularProfile_allDim
    (hd : 2 ≤ Module.finrank ℝ E)
    (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K)
    (hstar : StarConvex ℝ 0 K) (hsub : K ⊆ closedBall (0:E) 1)
    (hvol : (volume : Measure E) K ≠ 0)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hV : (volume : Measure E) (closedBall (0:E) r) = (volume : Measure E) K) :
    let B := closedBall (0:E) r
    let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
    let k : ℝ := 1+2/(Module.finrank ℝ E:ℝ)
    δ < 1 ∧ (∫ x : E, ‖x‖^2 ∂normalizedVolume B) *
      angularPowerProfile k δ ≤
      (∫ x : E, ‖x‖^2 ∂normalizedVolume K) -
        (∫ x : E, ‖x‖^2 ∂normalizedVolume B) := by
  dsimp only
  let B := closedBall (0:E) r
  let η := (unitBallProb : Measure E)
  let σ := η.map rayDirection
  let ρ := starRayLength K
  let d := Module.finrank ℝ E
  let v := r^d
  let c : ℝ := (d:ℝ)/((d:ℝ)+2)
  let k : ℝ := 1+2/(d:ℝ)
  have hdpos : 0 < Module.finrank ℝ E := by omega
  let I := ∫ u, min (ρ u^d) v ∂σ
  let T := ∫ u, ρ u^(d+2) ∂σ
  let _ : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map measurable_rayDirection.aemeasurable
  have hv : 0 < v := pow_pos hr _
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hρb (u : E) : ρ u ∈ Icc 0 1 := (starRayLength_mem K hK h0 u).1
  have hCutK : K = {x : E | ‖x‖ ≤ ρ (rayDirection x)} :=
    starRayLength_cutoff K hK h0 hstar hsub
  have hMassK := unitBall_cutoff_mass_allDim hdpos ρ hρ hρb
  change η.real {x : E | ‖x‖ ≤ ρ (rayDirection x)} = ∫ u, ρ u^d ∂σ at hMassK
  rw [← hCutK] at hMassK
  have hMomK := unitBall_cutoff_secondMoment_allDim hdpos ρ hρ hρb
  change (∫ x : E in {x : E | ‖x‖ ≤ ρ (rayDirection x)}, ‖x‖^2 ∂η) = c*T at hMomK
  rw [← hCutK] at hMomK
  have hCutB : B = {x : E | ‖x‖ ≤ (fun _ : E => r) (rayDirection x)} := by
    ext x
    simp [B,dist_zero_right]
  have hMassB := unitBall_cutoff_mass_allDim (E:=E) hdpos (fun _ => r)
    measurable_const (fun _ => ⟨hr.le,hr1⟩)
  change η.real {x : E | ‖x‖ ≤ (fun _ : E => r) (rayDirection x)} =
    ∫ _ : E, r^d ∂σ at hMassB
  rw [← hCutB, integral_const] at hMassB
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hMassB
  change η.real B = v at hMassB
  have hMomB := unitBall_cutoff_secondMoment_allDim (E:=E) hdpos (fun _ => r)
    measurable_const (fun _ => ⟨hr.le,hr1⟩)
  change (∫ x : E in {x : E | ‖x‖ ≤ (fun _ : E => r) (rayDirection x)}, ‖x‖^2 ∂η) =
    c*∫ _ : E, r^(d+2) ∂σ at hMomB
  rw [← hCutB,integral_const] at hMomB
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hMomB
  have hBsub : B ⊆ closedBall (0:E) 1 := closedBall_subset_closedBall hr1
  have hηV : η K = η B := by
    change (unitBallProb : Measure E) K = (unitBallProb : Measure E) B
    rw [unitBallProb_apply_eq_relative_volume K hK.measurableSet hsub,
      unitBallProb_apply_eq_relative_volume B isClosed_closedBall.measurableSet hBsub,hV]
  have hηrealK : η.real K = v := by
    exact (congrArg ENNReal.toReal hηV).trans hMassB
  have hMean : (∫ u, ρ u^d ∂σ) = v := hMassK.symm.trans hηrealK
  let ρI (u : E) := min (ρ u) r
  have hρI : Measurable ρI := hρ.min measurable_const
  have hρIb (u : E) : ρI u ∈ Icc 0 1 := ⟨le_min (hρb u).1 hr.le,
    (min_le_right _ _).trans hr1⟩
  have hCutI : B ∩ K = {x : E | ‖x‖ ≤ ρI (rayDirection x)} := by
    ext x
    change x ∈ B ∧ x ∈ K ↔ ‖x‖ ≤ min (ρ (rayDirection x)) r
    rw [hCutK]
    simp [B, dist_zero_right, and_comm]
  have hMassI := unitBall_cutoff_mass_allDim hdpos ρI hρI hρIb
  change η.real {x : E | ‖x‖ ≤ ρI (rayDirection x)} = ∫ u, ρI u^d ∂σ at hMassI
  rw [← hCutI] at hMassI
  have hMinPow (u : E) : ρI u^d = min (ρ u^d) v := by
    change (min (ρ u) r)^d = min (ρ u^d) (r^d)
    by_cases h : ρ u ≤ r
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ (hρb u).1 h d)]
    · have h' : r ≤ ρ u := le_of_not_ge h
      rw [min_eq_right h', min_eq_right (pow_le_pow_left₀ hr.le h' d)]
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
  have hMK : (∫ x : E, ‖x‖^2 ∂normalizedVolume K) = v⁻¹*(c*T) := by
    rw [hNormK, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change (η.real K)⁻¹*(∫ x : E in K, ‖x‖^2 ∂η) = _
    rw [hηrealK,hMomK]
  have hMB : (∫ x : E, ‖x‖^2 ∂normalizedVolume B) = v⁻¹*(c*r^(d+2)) := by
    rw [hNormB, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change (η.real B)⁻¹*(∫ x : E in B, ‖x‖^2 ∂η) = _
    rw [hMassB,hMomB]
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hdpos
  have hdk : (d:ℝ)*k=(d:ℝ)+2 := by
    unfold k
    field_simp [hdR.ne']
  have hk : 1 ≤ k := by unfold k; linarith [show 0 ≤ (2:ℝ)/(d:ℝ) by positivity]
  have hk2 : k ≤ 2 := by
    unfold k
    have hdreal : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    have h := (div_le_iff₀ (show 0 < (d:ℝ) by linarith)).mpr
      (show (2:ℝ) ≤ 1*(d:ℝ) by linarith)
    linarith
  have hpw (u : ℝ) (hu : 0 ≤ u) : (u^d)^k = u^(d+2) := by
    calc
      _ = (u^(d:ℝ))^k := by rw [Real.rpow_natCast]
      _ = u^((d:ℝ)*k) := (Real.rpow_mul hu _ _).symm
      _ = u^((d+2:ℕ):ℝ) := by rw [hdk,Nat.cast_add,Nat.cast_two]
      _ = _ := Real.rpow_natCast u (d+2)
  have hs := bounded_rpow_moment_missing_angular_profile σ (fun u => ρ u^d) (hρ.pow_const d)
    (fun u => ⟨pow_nonneg (hρb u).1 _, pow_le_one₀ (hρb u).1 (hρb u).2⟩) k hk hk2
  dsimp only at hs
  rw [hMean] at hs
  obtain ⟨hδlt,hs⟩ := hs hv
  have he (u : E) : (ρ u^d)^k = ρ u^(d+2) := hpw _ (hρb u).1
  simp_rw [he] at hs
  change v^k*(1+angularPowerProfile k ((v-I)/v)) ≤ T at hs
  have hvk : v^k=r^(d+2) := hpw r hr.le
  rw [hvk] at hs
  refine ⟨by rw [hδ]; exact hδlt,?_⟩
  change (∫ x : E, ‖x‖^2 ∂normalizedVolume B) *
    angularPowerProfile k ((volume : Measure E).real (B \ K) / (volume : Measure E).real B) ≤ _
  rw [hMB,hMK,hδ]
  have hc : 0 ≤ c := by unfold c; positivity
  have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg (inv_nonneg.mpr hv.le) hc)
  nlinarith only [hh]

#print axioms normalized_starBody_secondMoment_angularProfile_allDim
end ConvexDistancePolar
