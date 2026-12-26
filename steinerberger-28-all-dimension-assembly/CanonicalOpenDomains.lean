/- SPDX-License-Identifier: MIT -/
import CanonicalShapeValue
import Mathlib.Analysis.Normed.Module.Connected

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Open representative of a squared-radius canonical shell. When
the inner radius is zero the representative is the entire open ball. -/
def openCanonicalRegion (a b : ℝ) : Set E :=
  if a=0 then ball 0 (Real.sqrt b)
  else {x | Real.sqrt a < ‖x‖ ∧ ‖x‖ < Real.sqrt b}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem openCanonicalRegion_open (a b : ℝ) :
    IsOpen (openCanonicalRegion (E:=E) a b) := by
  unfold openCanonicalRegion
  split
  · exact isOpen_ball
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)

variable [Nontrivial E]

/-- Removing either spherical boundary does not modify the normalized
actual Lebesgue law, including the zero-inner-radius case. -/
theorem openCanonicalRegion_ae (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    openCanonicalRegion (E:=E) a b =ᵐ[(volume : Measure E)] squaredShell a b := by
  have hb : 0 < b := ha.trans_lt hab
  have hna : ∀ᵐ x ∂(volume : Measure E), x ∉ sphere 0 (Real.sqrt a) := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using
      (Measure.addHaar_sphere (volume : Measure E) (0:E) (Real.sqrt a))
  have hnb : ∀ᵐ x ∂(volume : Measure E), x ∉ sphere 0 (Real.sqrt b) := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using
      (Measure.addHaar_sphere (volume : Measure E) (0:E) (Real.sqrt b))
  filter_upwards [hna,hnb] with x hxa hxb
  have hxa' : ‖x‖ ≠ Real.sqrt a := by simpa [mem_sphere,dist_zero_right] using hxa
  have hxb' : ‖x‖ ≠ Real.sqrt b := by simpa [mem_sphere,dist_zero_right] using hxb
  have hasq := Real.sq_sqrt ha
  have hbsq := Real.sq_sqrt hb.le
  change (x ∈ openCanonicalRegion (E:=E) a b) = (x ∈ squaredShell a b)
  apply propext
  by_cases haz : a=0
  · rw [openCanonicalRegion,if_pos haz]
    change dist x 0 < Real.sqrt b ↔ (a ≤ ‖x‖^2 ∧ ‖x‖^2≤b)
    rw [dist_zero_right,haz]
    simp only [sq_nonneg,true_and]
    have hbiff : ‖x‖^2≤b ↔ ‖x‖≤Real.sqrt b := by
      simpa only [hbsq] using (sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg b))
    rw [hbiff]
    exact ⟨le_of_lt,fun h=>lt_of_le_of_ne h hxb'⟩
  · rw [openCanonicalRegion,if_neg haz]
    change (Real.sqrt a<‖x‖ ∧ ‖x‖<Real.sqrt b) ↔ (a≤‖x‖^2 ∧ ‖x‖^2≤b)
    have haiff : a≤‖x‖^2 ↔ Real.sqrt a≤‖x‖ := by
      simpa only [hasq] using (sq_le_sq₀ (Real.sqrt_nonneg a) (norm_nonneg x))
    have hbiff : ‖x‖^2≤b ↔ ‖x‖≤Real.sqrt b := by
      simpa only [hbsq] using (sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg b))
    rw [haiff,hbiff]
    exact ⟨fun h=>⟨h.1.le,h.2.le⟩,fun h=>⟨lt_of_le_of_ne h.1 hxa'.symm,lt_of_le_of_ne h.2 hxb'⟩⟩

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem annulus_pathConnected (r R : ℝ) (hr : 0 ≤ r) (hR : r<R)
    (hd : 1<Module.finrank ℝ E) :
    IsPathConnected ({x:E | r<‖x‖ ∧ ‖x‖<R}) := by
  have hRank : 1 < Module.rank ℝ E := by
    rw [←Module.finrank_eq_rank]
    exact_mod_cast hd
  let A := sphere (0:E) 1 ×ˢ Ioo r R
  let f : E×ℝ→E := fun p => p.2 • p.1
  have hA : IsPathConnected A :=
    (isPathConnected_sphere hRank 0 zero_le_one).prod ((convex_Ioo r R).isPathConnected (nonempty_Ioo.mpr hR))
  have hf : Continuous f := by unfold f; fun_prop
  have hEq : f '' A = {x:E | r<‖x‖ ∧ ‖x‖<R} := by
    ext x
    constructor
    · rintro ⟨⟨u,t⟩,hu,rfl⟩
      obtain ⟨hu,ht⟩ := hu
      have hun : ‖u‖=1 := by simpa [mem_sphere,dist_zero_right] using hu
      change r<‖t • u‖ ∧ ‖t • u‖<R
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hr.trans_lt ht.1),hun,mul_one]
      exact ht
    · intro hx
      have hxpos : 0<‖x‖ := hr.trans_lt hx.1
      refine ⟨(‖x‖⁻¹ • x,‖x‖),⟨?_,hx⟩,?_⟩
      · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
      · change ‖x‖ • (‖x‖⁻¹ • x)=x
        rw [smul_smul,mul_inv_cancel₀ hxpos.ne',one_smul]
  rw [←hEq]
  exact hA.image hf

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem openCanonicalRegion_pathConnected (a b : ℝ) (ha : 0≤a) (hab : a<b)
    (hd : 0<a → 1<Module.finrank ℝ E) :
    IsPathConnected (openCanonicalRegion (E:=E) a b) := by
  by_cases h : a=0
  · rw [openCanonicalRegion,if_pos h]
    exact isPathConnected_ball (Real.sqrt_pos.2 (ha.trans_lt hab))
  · rw [openCanonicalRegion,if_neg h]
    exact annulus_pathConnected (Real.sqrt a) (Real.sqrt b)
      (Real.sqrt_nonneg _) (Real.sqrt_lt_sqrt ha hab) (hd (lt_of_le_of_ne ha (Ne.symm h)))

/-- The same actual sharp fixed-volume objective is attained by an
open, connected domain, rather than merely a closed or measurable
representative. The canonical Borel classification supplies the witness. -/
theorem openDomainAttainment_of_canonical (v : ℝ≥0∞) (_hv : v≠0) (_hvt : v≠∞)
    (h : CanonicalShapeAt (E:=E) v) :
    ∃ U : Set E, IsOpen U ∧ IsConnected U ∧ (volume : Measure E) U=v ∧
      (∀ T : Set E, NullMeasurableSet T (volume : Measure E) →
        (volume : Measure E) T=v →
        pairExtendedVariance (fixedUniform v U) ≤ pairExtendedVariance (fixedUniform v T)) := by
  obtain ⟨a,b,ha,hab,hd,hB,hmin,_,_⟩ := h
  let U := openCanonicalRegion (E:=E) a b
  have hU := openCanonicalRegion_ae (E:=E) a b ha hab
  have hpath : IsPathConnected U := openCanonicalRegion_pathConnected a b ha hab (by
    intro hpos
    have hh : ¬ Module.finrank ℝ E≤4 := fun hk => hpos.ne' (hd.mpr hk)
    omega)
  refine ⟨U,openCanonicalRegion_open a b,hpath.isConnected,
    (measure_congr hU).trans hB.2.1,?_⟩
  intro T hT hTV
  obtain ⟨S,_,hSm,hST⟩ := hT.exists_measurable_superset_ae_eq
  have hSV : (volume : Measure E) S=v := (measure_congr hST).trans hTV
  rw [fixedUniform_congr v hU,← fixedUniform_congr v hST]
  exact hmin S hSm hSV

#print axioms openCanonicalRegion_ae
#print axioms annulus_pathConnected
#print axioms openCanonicalRegion_pathConnected
#print axioms openDomainAttainment_of_canonical
end ShellCanonicalIso
