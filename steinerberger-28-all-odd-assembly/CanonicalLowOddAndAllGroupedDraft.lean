/- SPDX-License-Identifier: MIT -/
/- R53 optional grouped draft: exact proof bodies retained, imports lifted. -/
import CanonicalMidOddNative
import OddLowCertificates


/- Begin CanonicalLowOddNative source (imports lifted). -/

set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace VarianceShellSeries
open VarianceMiddleBorel MiddleZ.Odd DistanceVarianceSet VarianceCut VarianceDGeFive
  DistanceVariancePolar VarianceRadialSeries VarianceShellReduction

/-- Extend the exact stationary-root row certificates to the remaining
odd dimensions below 13. -/
theorem certify_low_odd {k : ℕ} (h₁ : 2 ≤ k) (h₂ : k ≤ 5) :
    ∃ (p : List Int) (D : Int), exactOddRow (2*k+1) p D ∧
      (∃! t : ℝ, t ∈ Ioo 0 1 ∧ MiddleZ.qev (fExact (2*k+1)) t = 0) := by
  interval_cases k
  · exact ⟨_,_,lowNorm5,lowRoot5.1⟩
  · exact ⟨_,_,lowNorm7,lowRoot7.1⟩
  · exact ⟨_,_,lowNorm9,lowRoot9.1⟩
  · exact ⟨_,_,lowNorm11,lowRoot11.1⟩

/-- The generic exact geometric objective also realizes the certified
small-odd-dimensional stationary roots. This requires no low-dimension
coordinate-specific model. -/
theorem low_odd_normalized_benchmark {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {k : ℕ} (h₁ : 2 ≤ k) (h₂ : k ≤ 5) (hd : Module.finrank ℝ E = 2*k+1) :
    ∃ t ∈ Ioo (0:ℝ) 1, MiddleZ.qev (fExact (2*k+1)) t=0 ∧
      (∃! μ : Measure E, NormalizedOpt μ) ∧
      NormalizedBenchmark (E:=E) t (objective (2*k+1) t) := by
  obtain ⟨p,D,h,r⟩ := certify_low_odd h₁ h₂
  obtain ⟨t,⟨ht,htr⟩,hu⟩ := r
  have huniq := actual_odd_unique_centered_of_certificate (E:=E) (by omega) hd p D h
    ⟨t,⟨ht,htr⟩,hu⟩
  refine ⟨t,ht,htr,huniq,?_⟩
  intro μ hμ
  let F := objective (2*k+1)
  obtain ⟨u,hu₀,he,hI,hstat,hv⟩ :=
    VarianceShellReduction.centered_minimizer_ratio_stationary E hd F
      (actual_odd_shell_variance_objective (by omega) hd) hμ.1 hμ.2 (by omega)
  have hzero := (objective_stationary (2*k+1) (by omega) p D h _ hI).mp hstat
  have heq := hu _ ⟨hI,hzero⟩
  rw [heq] at hv
  exact ⟨u,hu₀,he,by simpa only [hd] using heq,hv⟩

#print axioms certify_low_odd
#print axioms low_odd_normalized_benchmark
end VarianceShellSeries

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Generic actual Borel canonical shell optimizer classification for
d=5,7,9,11, including competitors of infinite second moment. -/
theorem canonicalShellAt_dim_low_odd
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    {k : ℕ} (hlo : 2 ≤ k) (hhi : k ≤ 5)
    (hd : Module.finrank ℝ E = 2*k+1) :
    CanonicalShellAt (E:=E) v := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  obtain ⟨_,_,_,hU,hBench⟩ :=
    VarianceShellSeries.low_odd_normalized_benchmark (E:=E) hlo hhi hd
  obtain ⟨a,b,ha,hab,_,_,hB,hmin,hclass⟩ :=
    VarianceMiddleBorel.prescribed_volume_canonical_shell_evariance (by omega) hU hBench v hv hvt
  exact ⟨a,b,ha,hab,hB,hmin,hclass⟩

#print axioms canonicalShellAt_dim_low_odd
end ShellCanonicalIso

/- End original CanonicalLowOddNative source. -/

/- Begin CanonicalOddAllNative source (imports lifted). -/

set_option warningAsError true
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual native canonical shell optimizer classification for every odd
dimension 5 through 31. Both the small-odd and middle-odd certificates
instantiate the identical generic geometric theorem. -/
theorem canonicalShellAt_dim_odd_5_31
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    {k : ℕ} (hlo : 2 ≤ k) (hhi : k ≤ 15)
    (hd : Module.finrank ℝ E = 2*k+1) :
    CanonicalShellAt (E:=E) v := by
  by_cases hk : k ≤ 5
  · exact canonicalShellAt_dim_low_odd v hv hvt hlo hk hd
  · exact canonicalShellAt_dim_middle_odd v hv hvt (by omega) hhi hd

#print axioms canonicalShellAt_dim_odd_5_31
end ShellCanonicalIso

/- End original CanonicalOddAllNative source. -/
