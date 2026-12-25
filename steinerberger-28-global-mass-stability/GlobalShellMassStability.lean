/- SPDX-License-Identifier: MIT -/
import Full
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set VarianceCut DistanceVarianceTight
open scoped Topology ENNReal NNReal symmDiff
namespace Steinerberger28Stability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Translation preserves finite second moment and pair distance variance. -/
theorem translate_finite_pair_variance (μ : Measure E) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun x : E => ‖x‖^2) μ) (q : E) :
    Integrable (fun x : E => ‖x‖^2) (μ.map (fun x => x+q)) ∧
    pairDistanceVariance (μ.map (fun x => x+q)) = pairDistanceVariance μ := by
  let e := MeasurableEquiv.addRight q
  let f : E → E := e
  have hf : MeasurableEmbedding f := e.measurableEmbedding
  change Integrable (fun x : E => ‖x‖^2) (μ.map f) ∧
    pairDistanceVariance (μ.map f) = pairDistanceVariance μ
  constructor
  · rw [hf.integrable_map_iff]
    have hm : Integrable (fun x : E => 2 * ‖x‖ ^ 2 + 2 * ‖q‖ ^ 2) μ :=
      (h₂.const_mul 2).add (integrable_const _)
    have hg : Measurable (fun x : E => ‖x‖ ^ 2) := by fun_prop
    apply hm.mono' (hg.comp hf.measurable).aestronglyMeasurable
    filter_upwards [] with x
    change ‖‖x + q‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh : ‖x + q‖ ≤ ‖x‖ + ‖q‖ := norm_add_le x q
    nlinarith [norm_nonneg (x + q), norm_nonneg x, norm_nonneg q, sq_nonneg (‖x‖ - ‖q‖)]
  · rw [← pairDistVariance_agrees, ← pairDistVariance_agrees]
    unfold pairDistVariance
    rw [Measure.map_prod_map _ _ hf.measurable hf.measurable]
    rw [(hf.prodMap hf).integral_map, (hf.prodMap hf).integral_map]
    change (∫ p : E × E, dist (p.1 + q) (p.2 + q)^2 ∂(μ.prod μ)) -
      (∫ p : E × E, dist (p.1 + q) (p.2 + q) ∂(μ.prod μ)) ^ 2 = _
    simp [dist_eq_norm]

/- Translation of a positively oriented open shell is another exact open shell. -/
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem map_translated_open_shell (cap : Measure E) [cap.IsAddRightInvariant]
    (q z : E) (a b : ℝ) :
    (cap.restrict (translatedOpenShell q a b)).map (fun x => x+z) =
      cap.restrict (translatedOpenShell (q+z) a b) := by
  have hm : Measurable (fun x : E => x+z) := by fun_prop
  have hp : (fun x : E => x+z) ⁻¹' translatedOpenShell (q+z) a b =
      translatedOpenShell q a b := by
    ext x
    simp [translatedOpenShell, add_sub_add_right_eq_sub]
  rw [← hp, ← Measure.restrict_map hm (isOpen_translatedOpenShell (q+z) a b).measurableSet,
    map_add_right_eq_self]

/-- Global qualitative stability modulo translation for actual fixed-cap uniform
regions in dimensions at least five. Near-minimizers approach a genuine
positive-hole *minimizing* shell in symmetric-difference mass. The modulus is
existential and no shape regularity or convexity is required. -/
theorem near_minimizers_close_to_minimizing_shell
    {c : ℝ≥0∞} (hc : c < ∞) (hc0 : c ≠ 0)
    (hd : 5 ≤ Module.finrank ℝ E) (m : ℝ) (hm : 0 ≤ m)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν → m ≤ pairDistanceVariance ν)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    let cap : Measure E := c • (volume : Measure E)
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set E, MeasurableSet A → cap A = 1 →
      Integrable (fun x : E => ‖x‖^2) (cap.restrict A) →
      pairDistanceVariance (cap.restrict A) < m + δ →
      ∃ q : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧
        let S := translatedOpenShell q a b
        cap S = 1 ∧ Integrable (fun x : E => ‖x‖^2) (cap.restrict S) ∧
        pairDistanceVariance (cap.restrict S) = m ∧ cap (A ∆ S) < ε := by
  classical
  let cap : Measure E := c • (volume : Measure E)
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let : cap.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul volume hc0 hc.ne
  change ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set E, MeasurableSet A → cap A = 1 →
      Integrable (fun x : E => ‖x‖^2) (cap.restrict A) →
      pairDistanceVariance (cap.restrict A) < m + δ →
      ∃ q : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧
        let S := translatedOpenShell q a b
        cap S = 1 ∧ Integrable (fun x : E => ‖x‖^2) (cap.restrict S) ∧
        pairDistanceVariance (cap.restrict S) = m ∧ cap (A ∆ S) < ε
  by_contra! h
  let η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hη (n : ℕ) : 0 < η n := by unfold η; positivity
  choose A hmA hvol hmoment hV hsep using fun n => h (η n) (hη n)
  have htr (q : E) : cap.map (fun x => x+q) = cap := map_add_right_eq_self cap q
  let P : ℕ → ProbabilityMeasure E :=
    fun n => ⟨cap.restrict (A n), ⟨by rw [Measure.restrict_apply_univ, hvol]⟩⟩
  have hrec (n : ℕ) := recenter_capped_variance_map cap htr (P n)
    Measure.restrict_le_self (hmoment n)
  choose Pc hPc hiPc hzeroP hvarP hmapP using hrec
  have hcPc (n : ℕ) : CenteredCappedLaw c (Pc n : Measure E) :=
    ⟨(Pc n).prop, hPc n, hiPc n, hzeroP n⟩
  have hVeq (n : ℕ) :
      pairDistanceVariance (Pc n : Measure E) = pairDistanceVariance (cap.restrict (A n)) := by
    have he := hvarP n
    rw [pairDistVariance_agrees, pairDistVariance_agrees] at he
    exact he
  have ht : Tendsto (fun n => pairDistanceVariance (Pc n : Measure E)) atTop (𝓝 m) := by
    have hz : Tendsto η atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hη' : Tendsto (fun n => m + η n) atTop (𝓝 m) := by
      simpa only [add_zero] using tendsto_const_nhds.add hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hη'
      (fun n => hmin _ (hcPc n)) (fun n => (hVeq n).trans_le (hV n).le)
  obtain ⟨φ,_,μ,hweak,_,hμ2,hμv,q,hq,hqv⟩ :=
    capped_minimizing_subseq hc Pc hcPc m hm hmin ht
  obtain ⟨a,b,ha,hab,hshell⟩ :=
    VarianceDGeFive.centered_minimizer_shell_positive_hole_dim_ge_five hc hc0 hq
      (fun ν hν => hqv.trans_le (hmin ν hν)) hd
  let S := translatedOpenShell q (Real.sqrt a) (Real.sqrt b)
  have hu : (μ : Measure E) = cap.restrict S :=
    translated_shell_of_centered_pushforward_closed cap q μ ha hab hshell
  let Ac : ℕ → Set E := fun n => (fun x : E => x+(∫ x : E, x ∂(P (φ n) : Measure E))) ⁻¹' A (φ n)
  have hac (n : ℕ) : (Pc (φ n) : Measure E) = cap.restrict (Ac n) :=
    (hmapP (φ n)).trans (map_restrict_by_centering cap (A (φ n)) (hmA (φ n)) _)
  have hmAc (n : ℕ) : MeasurableSet (Ac n) := (hmA (φ n)).preimage (by fun_prop)
  have hmass := symmDiff_tendsto_zero_of_weak_restrict cap hweak
    (isOpen_translatedOpenShell q (Real.sqrt a) (Real.sqrt b)) hmAc hac hu
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hmass).2 _ hε).exists
  let z : E := ∫ x : E, x ∂(P (φ n) : Measure E)
  let T := translatedOpenShell (q+z) (Real.sqrt a) (Real.sqrt b)
  have hmap : (μ : Measure E).map (fun x => x+z) = cap.restrict T := by
    rw [hu, map_translated_open_shell]
  let _ : IsProbabilityMeasure (μ : Measure E) := μ.prop
  have hfinv := translate_finite_pair_variance μ hμ2 z
  rw [hmap,hμv] at hfinv
  have hcapT : cap T = 1 := by
    rw [← Measure.restrict_apply_univ, ← hmap,
      Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  have hf : (fun x : E => x+z) ⁻¹' T = S := by
    ext x
    simp [T,S,translatedOpenShell,add_sub_add_right_eq_sub]
  have hmass' : cap (A (φ n) ∆ T) < ε := by
    change cap (Ac n ∆ S) < ε at hn
    rw [show Ac n = (fun x : E => x+z) ⁻¹' A (φ n) from rfl, ← hf,
      ← preimage_symmDiff, measure_preimage_add_right cap z _] at hn
    exact hn
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsqab : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.le hab
  exact hsep (φ n) (q+z) (Real.sqrt a) (Real.sqrt b) hsqa hsqab ⟨hcapT,hfinv.1,hfinv.2,hmass'⟩

#print axioms translate_finite_pair_variance
#print axioms map_translated_open_shell
#print axioms near_minimizers_close_to_minimizing_shell
end Steinerberger28Stability
