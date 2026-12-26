/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Moments.Variance

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ShellCanonicalIso
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]

/-- Fixed physical-volume probability law, definitionally the same as
DistanceVarianceSet.uniformOn in the source dimension packages. -/
def fixedUniform (v : ℝ≥0∞) (S : Set E) : Measure E :=
  (v⁻¹ • (volume : Measure E)).restrict S

def pairExtendedVariance (μ : Measure E) : ℝ≥0∞ :=
  evariance (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ)

def squaredShell (a b : ℝ) : Set E := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}

def fixedCompetitor (v : ℝ≥0∞) (S : Set E) : Prop :=
  MeasurableSet S ∧ (volume : Measure E) S = v ∧
  Integrable (fun z : E × E => ‖z.1 - z.2‖^2)
    ((fixedUniform v S).prod (fixedUniform v S))

/-- The common canonical-attainment and Borel optimizer classification
assertion in the dimension-specific exact shell results. -/
def CanonicalShellAt (v : ℝ≥0∞) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ fixedCompetitor v (squaredShell (E:=E) a b) ∧
    (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
      pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) ≤
        pairExtendedVariance (fixedUniform v S)) ∧
    (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
      (∀ T : Set E, MeasurableSet T → (volume : Measure E) T = v →
        pairExtendedVariance (fixedUniform v S) ≤ pairExtendedVariance (fixedUniform v T)) →
      (∃ z : E, S =ᵐ[(volume : Measure E)] (fun x : E => x-z) ⁻¹' squaredShell a b) ∧
      ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem squaredShell_measurable (a b : ℝ) : MeasurableSet (squaredShell (E:=E) a b) := by
  unfold squaredShell
  exact (measurableSet_le measurable_const (by fun_prop : Measurable (fun x : E => ‖x‖^2))).inter
    (measurableSet_le (by fun_prop : Measurable (fun x : E => ‖x‖^2)) measurable_const)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F] in
theorem squaredShell_preimage (L : E ≃ₗᵢ[ℝ] F) (a b : ℝ) :
    L ⁻¹' squaredShell (E:=F) a b = squaredShell (E:=E) a b := by
  ext x; simp [squaredShell]

theorem fixedUniform_probability (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (S : Set E) (hvol : (volume : Measure E) S = v) :
    IsProbabilityMeasure (fixedUniform v S) := by
  refine ⟨?_⟩
  rw [fixedUniform, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
    hvol, ENNReal.inv_mul_cancel hv hvt]

theorem fixedUniform_preimage_map (L : E ≃ₗᵢ[ℝ] F) (v : ℝ≥0∞) (S : Set F)
    (hS : MeasurableSet S) :
    (fixedUniform v (L ⁻¹' S)).map L = fixedUniform v S := by
  unfold fixedUniform
  rw [← Measure.restrict_map L.continuous.measurable hS, Measure.map_smul,
    L.measurePreserving.map_eq]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem pairExtendedVariance_map_isometry (L : E ≃ₗᵢ[ℝ] F)
    (μ : Measure E) [SFinite μ] :
    pairExtendedVariance (μ.map L) = pairExtendedVariance μ := by
  let G : E × E ≃ᵐ F × F :=
    L.toHomeomorph.toMeasurableEquiv.prodCongr L.toHomeomorph.toMeasurableEquiv
  have he : (μ.map L).prod (μ.map L) = (μ.prod μ).map G :=
    Measure.map_prod_map _ _ L.continuous.measurable L.continuous.measurable
  have hnorm (p : E × E) : ‖(G p).1 - (G p).2‖ = ‖p.1-p.2‖ := by
    change ‖L p.1-L p.2‖ = _
    rw [← L.map_sub, L.norm_map]
  unfold pairExtendedVariance evariance
  rw [he, integral_map_equiv, lintegral_map_equiv]
  simp only [hnorm]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem pairSecond_map_isometry (L : E ≃ₗᵢ[ℝ] F)
    (μ : Measure E) [SFinite μ] :
    Integrable (fun p : F × F => ‖p.1 - p.2‖^2) ((μ.map L).prod (μ.map L)) ↔
      Integrable (fun p : E × E => ‖p.1 - p.2‖^2) (μ.prod μ) := by
  let G : E × E ≃ᵐ F × F :=
    L.toHomeomorph.toMeasurableEquiv.prodCongr L.toHomeomorph.toMeasurableEquiv
  have he : (μ.map L).prod (μ.map L) = (μ.prod μ).map G :=
    Measure.map_prod_map _ _ L.continuous.measurable L.continuous.measurable
  have hnorm (p : E × E) : ‖(G p).1 - (G p).2‖ = ‖p.1-p.2‖ := by
    change ‖L p.1-L p.2‖ = _
    rw [← L.map_sub, L.norm_map]
  have hf : ((fun p : F × F => ‖p.1-p.2‖^2) ∘ G) = (fun p : E × E => ‖p.1-p.2‖^2) := by
    funext p; simp only [Function.comp_apply, hnorm]
  rw [he, integrable_map_equiv, hf]

theorem fixedValue_preimage (L : E ≃ₗᵢ[ℝ] F) (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (S : Set F) (hS : MeasurableSet S) (hvol : (volume : Measure F) S = v) :
    pairExtendedVariance (fixedUniform v S) =
      pairExtendedVariance (fixedUniform v (L ⁻¹' S)) := by
  have hP : (volume : Measure E) (L ⁻¹' S) = v := by
    rw [L.measurePreserving.measure_preimage hS.nullMeasurableSet, hvol]
  let _ := fixedUniform_probability v hv hvt (L ⁻¹' S) hP
  rw [← fixedUniform_preimage_map L v S hS, pairExtendedVariance_map_isometry]

theorem fixedCompetitor_preimage_iff (L : E ≃ₗᵢ[ℝ] F) (v : ℝ≥0∞)
    (hv : v ≠ 0) (hvt : v ≠ ∞) (S : Set F) (hS : MeasurableSet S)
    (hvol : (volume : Measure F) S = v) :
    fixedCompetitor v S ↔ fixedCompetitor v (L ⁻¹' S) := by
  have hPm : MeasurableSet (L ⁻¹' S) := hS.preimage L.continuous.measurable
  have hP : (volume : Measure E) (L ⁻¹' S) = v := by
    rw [L.measurePreserving.measure_preimage hS.nullMeasurableSet, hvol]
  let _ := fixedUniform_probability v hv hvt (L ⁻¹' S) hP
  unfold fixedCompetitor
  simp only [hS,hvol,hPm,hP,true_and]
  rw [← fixedUniform_preimage_map L v S hS, pairSecond_map_isometry]

/-- Attainment, optimality and optimizer classification of the actual
extended pair distance variance transport through any linear isometry.
No approximation, finite moment restriction on competitors, or change
of physical volume/radii. -/
theorem canonicalShellAt_of_isometry (L : E ≃ₗᵢ[ℝ] F) (v : ℝ≥0∞)
    (hv : v ≠ 0) (hvt : v ≠ ∞) :
    CanonicalShellAt (E:=E) v → CanonicalShellAt (E:=F) v := by
  rintro ⟨a,b,ha,hab,hB,hmin,hclass⟩
  let T₀ : Set F := squaredShell a b
  have hTm : MeasurableSet T₀ := squaredShell_measurable _ _
  have hpre : L ⁻¹' T₀ = squaredShell (E:=E) a b := squaredShell_preimage L a b
  have hTv : (volume : Measure F) T₀ = v := by
    rw [← L.measurePreserving.measure_preimage hTm.nullMeasurableSet, hpre]
    exact hB.2.1
  have hT₀ : fixedCompetitor v T₀ :=
    (fixedCompetitor_preimage_iff L v hv hvt T₀ hTm hTv).mpr (hpre ▸ hB)
  have hTval : pairExtendedVariance (fixedUniform v T₀) =
      pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) := by
    rw [fixedValue_preimage L v hv hvt T₀ hTm hTv, hpre]
  refine ⟨a,b,ha,hab,hT₀,?_,?_⟩
  · intro S hSm hSv
    have hP := L.measurePreserving.measure_preimage hSm.nullMeasurableSet
    rw [hSv] at hP
    rw [show squaredShell (E:=F) a b = T₀ from rfl, hTval,
      fixedValue_preimage L v hv hvt S hSm hSv]
    exact hmin _ (hSm.preimage L.continuous.measurable) hP
  · intro S hSm hSv hopt
    let P : Set E := L ⁻¹' S
    have hPm : MeasurableSet P := hSm.preimage L.continuous.measurable
    have hPv : (volume : Measure E) P = v := by
      unfold P
      rw [L.measurePreserving.measure_preimage hSm.nullMeasurableSet, hSv]
    have hPS : pairExtendedVariance (fixedUniform v S) =
        pairExtendedVariance (fixedUniform v P) := fixedValue_preimage L v hv hvt S hSm hSv
    have hPopt : ∀ U : Set E, MeasurableSet U → (volume : Measure E) U = v →
        pairExtendedVariance (fixedUniform v P) ≤ pairExtendedVariance (fixedUniform v U) := by
      intro U hUm hUv
      have hV := L.symm.measurePreserving.measure_preimage hUm.nullMeasurableSet
      rw [hUv] at hV
      rw [← hPS, fixedValue_preimage L.symm v hv hvt U hUm hUv]
      exact hopt _ (hUm.preimage L.symm.continuous.measurable) hV
    obtain ⟨⟨z,hz⟩,hnc⟩ := hclass P hPm hPv hPopt
    constructor
    · refine ⟨L z,?_⟩
      have hh := L.symm.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hz
      filter_upwards [hh] with y hy
      change (L (L.symm y) ∈ S) = (L.symm y-z ∈ squaredShell (E:=E) a b) at hy
      change (y ∈ S) = (y-L z ∈ squaredShell (E:=F) a b)
      rw [← squaredShell_preimage L a b] at hy
      simpa only [Set.mem_preimage, L.map_sub, L.apply_symm_apply] using hy
    · intro K hK hKS
      apply hnc (L ⁻¹' K) (hK.linear_preimage L.toLinearEquiv.toLinearMap)
      exact L.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hKS

theorem canonicalShellAt_iff_isometry (L : E ≃ₗᵢ[ℝ] F) (v : ℝ≥0∞)
    (hv : v ≠ 0) (hvt : v ≠ ∞) :
    CanonicalShellAt (E:=E) v ↔ CanonicalShellAt (E:=F) v :=
  ⟨canonicalShellAt_of_isometry L v hv hvt,
    canonicalShellAt_of_isometry L.symm v hv hvt⟩

end ShellCanonicalIso

#print axioms ShellCanonicalIso.pairExtendedVariance_map_isometry
#print axioms ShellCanonicalIso.pairSecond_map_isometry
#print axioms ShellCanonicalIso.canonicalShellAt_of_isometry
#print axioms ShellCanonicalIso.canonicalShellAt_iff_isometry
