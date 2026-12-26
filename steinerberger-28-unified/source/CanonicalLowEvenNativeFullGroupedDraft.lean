/- SPDX-License-Identifier: MIT -/
-- DRAFT: generic actual d=6,8 native optimizer adapter.
import MiddleEvenGeometricWithCanonical
import LowEvenScalarBridgeGrouped
import LowEvenHighCutoffDraft
import CanonicalIsometry

set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal

namespace VarianceShellSeries
open VarianceCut VarianceDGeFive DistanceVariancePolar VarianceRadialSeries
  VarianceShellReduction VarianceMiddleBorel DistanceVarianceSet VarianceMiddleEvenCut

theorem low_even_dimension_cases {d : ℕ}
    (hlo : 6 ≤ d) (hhi : d ≤ 8) (he : Even d) : d=6 ∨ d=8 := by
  obtain ⟨k,hk⟩ := he
  omega

theorem low_even_actual_station_root {d : ℕ}
    (hlo : 6 ≤ d) (hhi : d ≤ 8) (he : Even d) :
    ∃! t : ℝ, t ∈ Icc 0 (lowEvenCutoff d) ∧ actualEvenStation d t=0 := by
  obtain rfl | rfl := low_even_dimension_cases hlo hhi he
  · simpa only [lowEvenCutoff,lowEvenCutoffNumerator,show ((750:ℕ):ℝ)/1000=3/4 by norm_num] using six_actual_station_root
  · simpa only [lowEvenCutoff,lowEvenCutoffNumerator,show ((850:ℕ):ℝ)/1000=17/20 by norm_num] using eight_actual_station_root

theorem low_even_abs_summable {d : ℕ}
    (hlo : 6 ≤ d) (hhi : d ≤ 8) (he : Even d) : Summable (fun j => |evenC d j|) := by
  obtain rfl | rfl := low_even_dimension_cases hlo hhi he
  · exact six_evenC_abs_summable
  · exact eight_evenC_abs_summable

theorem low_even_normalized_optimal_ratio {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {d : ℕ} (hlo : 6 ≤ d) (hhi : d ≤ 8) (he : Even d) (hdE : Module.finrank ℝ E=d)
    {μ : Measure E} (hμ : NormalizedOpt μ) :
    ∃ u > 0, μ=volumeShellMeasure E u (u+1) ∧
      normalizedRatio d u ∈ Icc 0 (lowEvenCutoff d) ∧
      actualEvenStation d (normalizedRatio d u)=0 ∧
      pairDistanceVariance μ = shellVarianceScalar d (evenC d) (normalizedRatio d u) := by
  let F := shellVarianceScalar d (evenC d)
  obtain ⟨u,hu,heq,ht,hmin,hV⟩ := centered_minimizer_ratio_min E hdE F
    (actual_even_shell_variance_scalar (by omega) hdE) hμ.1 hμ.2 (by omega)
  have hsmall : normalizedRatio d u < lowEvenCutoff d := by
    by_contra! h
    have hbad := even_low_actual_shell_above_ball hdE he hlo hhi hu.le h
    have hμ₀ := hμ.2 _ (volumeShellMeasure_one_centered E (u:=0) le_rfl)
    rw [heq] at hμ₀
    exact (not_lt_of_ge hμ₀) (by simpa only [zero_add] using hbad)
  have hC := low_even_abs_summable hlo hhi he
  have hW := seriesW_hasDerivAt (show 0<d by omega) (evenC d) hC
    (fun j _ => nonresonance_of_even he j) ht
  have hStation := shell_station_of_local_min (show 0 < d by omega) (evenC d) (seriesJ d (evenC d))
    ht hW (hmin.isLocalMin (isOpen_Ioo.mem_nhds ht))
  exact ⟨u,hu,heq,⟨ht.1.le,hsmall.le⟩,hStation,hV⟩

theorem low_even_normalized_benchmark {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {d : ℕ} (hlo : 6 ≤ d) (hhi : d ≤ 8) (he : Even d) (hdE : Module.finrank ℝ E=d) :
    ∃ t ∈ Icc 0 (lowEvenCutoff d),
      actualEvenStation d t=0 ∧ (∃! μ : Measure E, NormalizedOpt μ) ∧
      NormalizedBenchmark (E:=E) t (shellVarianceScalar d (evenC d) t) := by
  have hd : 0 < d := by omega
  obtain ⟨t,⟨ht,hFt⟩,hU⟩ := low_even_actual_station_root hlo hhi he
  obtain ⟨μ, hμ, hM⟩ := exists_centered_capped_minimizer (hdE.symm ▸ hd)
    (unitCap_lt_top (Space:=E)) (unitCap_ne_zero (Space:=E))
  have hμ' : NormalizedOpt μ := ⟨hμ,hM⟩
  have hBench : NormalizedBenchmark (E:=E) t (shellVarianceScalar d (evenC d) t) := by
    intro ν hν
    obtain ⟨u,hu,heq,ht',hF',hV⟩ := low_even_normalized_optimal_ratio hlo hhi he hdE hν
    have hRatio := hU _ ⟨ht',hF'⟩
    rw [hRatio] at hV
    exact ⟨u,hu,heq,by simpa only [hdE] using hRatio,hV⟩
  refine ⟨t,ht,hFt,⟨μ,hμ',?_⟩,hBench⟩
  intro ν hν
  obtain ⟨u,hu,hμu,hRu,_⟩ := hBench μ hμ'
  obtain ⟨v,hv,hνv,hRv,_⟩ := hBench ν hν
  have hEq := normalizedRatio_injOn (hdE.symm ▸ hd) hv hu (hRv.trans hRu.symm)
  rw [hνv,hμu,hEq]

#print axioms low_even_actual_station_root
#print axioms low_even_abs_summable
#print axioms low_even_normalized_optimal_ratio
#print axioms low_even_normalized_benchmark
end VarianceShellSeries

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Generic actual canonical shell optimizer classification for dimensions
six and eight, avoiding both concrete Borel monoliths. -/
theorem canonicalShellAt_dim_low_even
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hlo : 6 ≤ Module.finrank ℝ E) (hhi : Module.finrank ℝ E ≤ 8)
    (he : Even (Module.finrank ℝ E)) :
    CanonicalShellAt (E:=E) v := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  obtain ⟨_,_,_,hU,hBench⟩ :=
    VarianceShellSeries.low_even_normalized_benchmark (E:=E) hlo hhi he rfl
  obtain ⟨a,b,ha,hab,_,_,hB,hmin,hclass⟩ :=
    VarianceMiddleBorel.prescribed_volume_canonical_shell_evariance (by omega) hU hBench v hv hvt
  exact ⟨a,b,ha,hab,hB,hmin,hclass⟩

#print axioms canonicalShellAt_dim_low_even
end ShellCanonicalIso
