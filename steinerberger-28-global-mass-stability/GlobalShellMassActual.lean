/- SPDX-License-Identifier: MIT -/
import GlobalShellMassStability
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set VarianceCut DistanceVarianceTight ProbabilityTheory
open scoped Topology ENNReal NNReal symmDiff
namespace Steinerberger28Stability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Global stability of the actual fixed-volume extended variance in every
dimension at least five. The normalized missing/excess volume tends uniformly
to zero as the variance approaches its finite optimum, modulo a translation
of an exact minimizing shell. Infinite-second-moment competitors are included
in the global lower bound but cannot satisfy the strict near-optimality bound. -/
theorem prescribed_volume_extended_shell_mass_stability
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) (hd : 5 ≤ Module.finrank ℝ E) :
    let V := fun A : Set E => evariance (fun p : E × E => ‖p.1 - p.2‖)
        ((DistanceVarianceSet.uniformOn v A).prod (DistanceVarianceSet.uniformOn v A))
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      (∀ A : Set E, (volume : Measure E) A = v → M ≤ V A) ∧
      (∃ S : Set E, MeasurableSet S ∧ (volume : Measure E) S = v ∧ V S = M) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ A : Set E, MeasurableSet A → (volume : Measure E) A = v →
          V A < M + ENNReal.ofReal δ →
          ∃ q : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧
            let S := translatedOpenShell q a b
            (volume : Measure E) S = v ∧ V S = M ∧
            (volume : Measure E) (A ∆ S) / v < ε := by
  classical
  let cap : Measure E := v⁻¹ • (volume : Measure E)
  let V := fun A : Set E => evariance (fun p : E × E => ‖p.1 - p.2‖)
        ((cap.restrict A).prod (cap.restrict A))
  have hc : v⁻¹ < ∞ := lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hv)
  have hc0 : v⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hvt
  have hcap (A : Set E) : cap A = 1 ↔ (volume : Measure E) A = v := by
    unfold cap
    rw [Measure.smul_apply, smul_eq_mul]
    exact ⟨fun h => by
      simpa only [ENNReal.mul_inv_cancel_left hv hvt, mul_one] using congrArg (fun t => v*t) h,
      fun h => by rw [h, ENNReal.inv_mul_cancel hv hvt]⟩
  obtain ⟨μ,hμ,hmin⟩ := exists_centered_capped_minimizer (E:=E) (by omega) hc hc0
  obtain ⟨a,b,ha,hab,hs⟩ :=
    VarianceDGeFive.centered_minimizer_shell_positive_hole_dim_ge_five hc hc0 hμ hmin hd
  obtain ⟨κ,hκ,hco⟩ := uniform_centered_mean_coercivity (E := E)
  let m := pairDistanceVariance μ
  have hm : 0 ≤ m := (mul_nonneg hκ.le (sq_nonneg _)).trans (hco hμ)
  let S : Set E := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}
  let _ : IsProbabilityMeasure μ := hμ.probability
  have hs1 : cap S = 1 := by rw [← Measure.restrict_apply_univ, ← hs, measure_univ]
  have hiS : Integrable (fun x : E => ‖x‖^2) (cap.restrict S) := hs ▸ hμ.h₂
  have hp (A : Set E) (hA : cap A = 1) : IsProbabilityMeasure (cap.restrict A) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have he (A : Set E) (hA : cap A = 1) : V A =
      if Integrable (fun x : E => ‖x‖^2) (cap.restrict A) then
        ENNReal.ofReal (pairDistanceVariance (cap.restrict A)) else ∞ := by
    let _ := hp A hA
    exact evariance_eq_ambient_second _
  have hvS : V S = ENNReal.ofReal m := by rw [he S hs1, if_pos hiS, ← hs]
  have hSM : MeasurableSet S := ((isClosed_le continuous_const (continuous_norm.pow 2)).inter
    (isClosed_le (continuous_norm.pow 2) continuous_const)).measurableSet
  change ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      (∀ A : Set E, (volume : Measure E) A = v → M ≤ V A) ∧
      (∃ S : Set E, MeasurableSet S ∧ (volume : Measure E) S = v ∧ V S = M) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ A : Set E, MeasurableSet A → (volume : Measure E) A = v →
          V A < M + ENNReal.ofReal δ →
          ∃ q : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧
            let S := translatedOpenShell q a b
            (volume : Measure E) S = v ∧ V S = M ∧
            (volume : Measure E) (A ∆ S) / v < ε
  refine ⟨ENNReal.ofReal m, ENNReal.ofReal_ne_top,?_,⟨S,hSM,(hcap S).mp hs1,hvS⟩,?_⟩
  · intro A hA
    have hA1 := (hcap A).mpr hA
    rw [he A hA1]
    split_ifs with hi
    · let P : ProbabilityMeasure E := ⟨cap.restrict A, hp A hA1⟩
      have htr (q : E) : cap.map (fun x => x+q) = cap := by
        unfold cap
        rw [Measure.map_smul, map_add_right_eq_self]
      obtain ⟨ν,hν,hν₂,hν₀,heq⟩ := recenter_capped_variance cap htr P Measure.restrict_le_self hi
      rw [pairDistVariance_agrees,pairDistVariance_agrees] at heq
      exact ENNReal.ofReal_le_ofReal ((hmin _ ⟨ν.prop,hν,hν₂,hν₀⟩).trans_eq heq)
    · exact le_top
  · intro ε hε
    obtain ⟨δ,hδ,hclose⟩ := near_minimizers_close_to_minimizing_shell hc hc0 hd m hm hmin hε
    refine ⟨δ,hδ,?_⟩
    intro A hmA hA hV
    have hA1 := (hcap A).mpr hA
    rw [he A hA1, ← ENNReal.ofReal_add hm hδ.le] at hV
    split_ifs at hV with hi
    · have hVr : pairDistanceVariance (cap.restrict A) < m+δ :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < m+δ)).mp hV
      obtain ⟨q,a',b',ha',hab',hT,hiT,hVm,hMass⟩ := hclose A hmA hA1 hi hVr
      let T := translatedOpenShell q a' b'
      refine ⟨q,a',b',ha',hab',(hcap T).mp hT,?_,?_⟩
      · rw [he T hT, if_pos hiT,hVm]
      · change (volume : Measure E) (A ∆ T) / v < ε
        simpa only [cap,Measure.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using hMass
    · exact (not_lt_of_ge le_top hV).elim

#print axioms prescribed_volume_extended_shell_mass_stability
end Steinerberger28Stability
