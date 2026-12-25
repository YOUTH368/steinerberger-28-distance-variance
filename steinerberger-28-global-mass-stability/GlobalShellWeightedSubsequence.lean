/- SPDX-License-Identifier: MIT -/
import Full
import WeakPairMoment
import WeightedSymmDiff
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set VarianceCut DistanceVarianceTight
open scoped Topology ENNReal NNReal symmDiff
namespace Steinerberger28Stability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A centered fixed-cap minimizing sequence admits a subsequence converging
in mass and quadratic weighted symmetric difference to an actual minimizing
positive-hole centered shell. No uniqueness theorem or regularity of the
competitors is needed. -/
theorem centered_minimizing_sequence_weighted_shell_subseq
    {c : ℝ≥0∞} (hc : c < ∞) (hc0 : c ≠ 0)
    (hd : 5 ≤ Module.finrank ℝ E) (m : ℝ) (hm : 0 ≤ m)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν → m ≤ pairDistanceVariance ν)
    (A : ℕ → Set E)
    (hAm : ∀ n, MeasurableSet (A n))
    (hA : ∀ n, CenteredCappedLaw c ((c • (volume : Measure E)).restrict (A n)))
    (ht : Tendsto (fun n => pairDistanceVariance ((c • (volume : Measure E)).restrict (A n)))
       atTop (𝓝 m)) :
    let cap : Measure E := c • (volume : Measure E)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a b : ℝ, 0 < a ∧ a < b ∧
      let S := translatedOpenShell (0:E) a b
      cap S = 1 ∧ pairDistanceVariance (cap.restrict S) = m ∧
      Tendsto (fun n => cap (A (φ n) ∆ S)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫⁻ x in A (φ n) ∆ S, ENNReal.ofReal (‖x‖^2) ∂cap) atTop (𝓝 0) := by
  let cap : Measure E := c • (volume : Measure E)
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let : cap.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul volume hc0 hc.ne
  let P : ℕ → ProbabilityMeasure E := fun n => ⟨cap.restrict (A n),(hA n).probability⟩
  have hp (n : ℕ) : CenteredCappedLaw c (P n : Measure E) := hA n
  have htP : Tendsto (fun n => pairDistanceVariance (P n : Measure E)) atTop (𝓝 m) := ht
  obtain ⟨φ,hφ,μ,hweak,hμcap,hμ2,hμv,q,hq,hqv⟩ :=
    capped_minimizing_subseq hc P hp m hm hmin htP
  obtain ⟨κ,hκ,hco⟩ := uniform_centered_mean_coercivity (E:=E)
  obtain ⟨U,hU⟩ := htP.bddAbove_range
  have huV (n : ℕ) : pairDistanceVariance (P n : Measure E) ≤ U := hU (mem_range_self n)
  have hbound (n : ℕ) : (∫ x : E, ‖x‖^2 ∂(P n : Measure E)) ≤ U+U/κ := by
    have hsq : (innerSpaceMean (P n : Measure E) (P n : Measure E))^2 ≤ U/κ := by
      rw [le_div_iff₀ hκ, mul_comm]
      exact (hco (hp n)).trans (huV n)
    have hV := huV n
    rw [pairDistanceVariance,centered_pair_square _ (hp n).firstMoment
      (hp n).h₂ (hp n).centered] at hV
    have hnon : 0 ≤ ∫ x : E, ‖x‖^2 ∂(P n : Measure E) :=
      integral_nonneg (fun _ => sq_nonneg _)
    linarith
  let C := max 0 (max (U+U/κ) (∫ x : E, ‖x‖^2 ∂(μ : Measure E)))
  have hC : 0≤C := le_max_left _ _
  have hCn (n : ℕ) : (∫ x : E, ‖x‖^2 ∂(P (φ n) : Measure E))≤C :=
    (hbound (φ n)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCμ : (∫ x : E, ‖x‖^2 ∂(μ : Measure E))≤C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hcenter : (∫ x : E, x ∂(μ : Measure E))=0 :=
    GlobalVarianceStability.centered_of_weak_bdd_norm_sq hweak
      (fun n => (hp (φ n)).h₂) hμ2 C hC hCn hCμ (fun n => (hp (φ n)).centered)
  let _ : IsProbabilityMeasure (μ : Measure E) := μ.prop
  have hqzero : q=0 := GlobalVarianceStability.center_map_eq_zero_of_centered hμ2 hcenter hq.centered
  obtain ⟨a,b,ha,hab,hshell⟩ :=
    VarianceDGeFive.centered_minimizer_shell_positive_hole_dim_ge_five hc hc0 hq
      (fun ν hν => hqv.trans_le (hmin ν hν)) hd
  let S := translatedOpenShell (0:E) (Real.sqrt a) (Real.sqrt b)
  have hu : (μ : Measure E) = cap.restrict S := by
    rw [hqzero] at hshell
    exact translated_shell_of_centered_pushforward_closed cap 0 μ ha hab hshell
  have hmS : MeasurableSet S := (isOpen_translatedOpenShell 0 (Real.sqrt a) (Real.sqrt b)).measurableSet
  have hS1 : cap S = 1 := by rw [← Measure.restrict_apply_univ, ← hu, measure_univ]
  have hmass := symmDiff_tendsto_zero_of_weak_restrict cap hweak
    (isOpen_translatedOpenShell 0 (Real.sqrt a) (Real.sqrt b))
    (fun n => hAm (φ n)) (fun n => rfl) hu
  have hmean := GlobalVarianceStability.pair_mean_tendsto_of_weak_bdd_norm_sq hweak
     (fun n => (hp (φ n)).h₂) hμ2 C hC hCn hCμ
  simp only [dist_eq_norm] at hmean
  change Tendsto (fun n => innerSpaceMean (P (φ n) : Measure E) (P (φ n) : Measure E))
    atTop (𝓝 (innerSpaceMean (μ : Measure E) (μ : Measure E))) at hmean
  have hμLaw : CenteredCappedLaw c (μ : Measure E) := ⟨μ.prop,hμcap,hμ2,hcenter⟩
  have hV := htP.comp hφ.tendsto_atTop
  have hid (n : ℕ) : pairDistanceVariance (P (φ n) : Measure E) =
    2*(∫ x : E, ‖x‖^2 ∂(P (φ n) : Measure E)) -
      (innerSpaceMean (P (φ n) : Measure E) (P (φ n) : Measure E))^2 := by
    rw [pairDistanceVariance,centered_pair_square _ (hp (φ n)).firstMoment (hp (φ n)).h₂ (hp (φ n)).centered]
  have hidμ : m = 2*(∫ x : E, ‖x‖^2 ∂(μ : Measure E)) -
      (innerSpaceMean (μ : Measure E) (μ : Measure E))^2 := by
    rw [← hμv, pairDistanceVariance,centered_pair_square _ hμLaw.firstMoment hμ2 hcenter]
  have hmoment := GlobalVarianceStability.second_moment_tendsto_of_cost_mean hmean hV hid hidμ
  have hMomentS : Tendsto (fun n => ∫ x in A (φ n), ‖x‖^2 ∂cap) atTop
     (𝓝 (∫ x in S, ‖x‖^2 ∂cap)) := by
    rw [hu] at hmoment
    exact hmoment
  have hSf : IntegrableOn (fun x:E=>‖x‖^2) S cap := by
    change Integrable (fun x:E=>‖x‖^2) (cap.restrict S)
    rw [← hu]
    exact hμ2
  have hAf (n : ℕ) : IntegrableOn (fun x:E=>‖x‖^2) (A (φ n)) cap := (hp (φ n)).h₂
  have hB : 0≤b := (ha.trans hab).le
  have hSb : ∀ x∈S, ‖x‖^2≤b := by
    intro x hx
    change Real.sqrt a < ‖x-0‖ ∧ ‖x-0‖ < Real.sqrt b at hx
    rw [sub_zero] at hx
    calc ‖x‖^2 ≤ (Real.sqrt b)^2 := pow_le_pow_left₀ (norm_nonneg _) hx.2.le 2
      _ = b := Real.sq_sqrt hB
  have hw := GlobalVarianceStability.weighted_symmDiff_lintegral_tendsto
    (fun n => hAm (φ n)) hmS (by rw [hS1]; simp) hAf hSf
    (fun _ => sq_nonneg _) b hB hSb hmass hMomentS
  refine ⟨φ,hφ,Real.sqrt a,Real.sqrt b,Real.sqrt_pos.2 ha,Real.sqrt_lt_sqrt ha.le hab,hS1,?_,hmass,hw⟩
  rw [← hu,hμv]

#print axioms centered_minimizing_sequence_weighted_shell_subseq
end Steinerberger28Stability
