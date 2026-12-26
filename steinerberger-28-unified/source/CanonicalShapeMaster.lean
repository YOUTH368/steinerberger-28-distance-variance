/- SPDX-License-Identifier: MIT -/
import CanonicalBallIsometry
set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal
namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem fixedUniform_congr (v : ℝ≥0∞) {S T : Set E}
    (h : S =ᵐ[(volume : Measure E)] T) : fixedUniform v S=fixedUniform v T := by
  unfold fixedUniform
  rw [Measure.restrict_smul,Measure.restrict_smul,Measure.restrict_congr_set h]

theorem fixedUniform_translate (v : ℝ≥0∞) (S : Set E) (z : E) :
    (fixedUniform v S).map (fun x : E => x+z) =
      fixedUniform v ((fun x : E => x-z) ⁻¹' S) := by
  let T : E ≃ᵐ E := MeasurableEquiv.addRight z
  have hT : (T : E → E)=fun x : E=>x+z := rfl
  rw [←hT]
  unfold fixedUniform
  have hs : T ⁻¹' ((fun x : E=>x-z) ⁻¹' S)=S := by
    ext x
    simp [hT]
  calc
    _=((v⁻¹ • (volume : Measure E)).restrict (T ⁻¹' ((fun x : E=>x-z) ⁻¹' S))).map T := by rw [hs]
    _=_ := by
      rw [← T.measurableEmbedding.restrict_map,Measure.map_smul,hT,
        (measurePreserving_add_right volume z).map_eq]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pairExtendedVariance_map_translate (μ : Measure E) [SFinite μ] (z : E) :
    pairExtendedVariance (μ.map (fun x : E=>x+z))=pairExtendedVariance μ := by
  let T : E ≃ᵐ E := MeasurableEquiv.addRight z
  let H : E × E ≃ᵐ E × E := T.prodCongr T
  have he : (μ.map (fun x : E=>x+z)).prod (μ.map (fun x : E=>x+z))=(μ.prod μ).map H :=
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)
  have hnorm (p : E×E) : ‖(H p).1-(H p).2‖=‖p.1-p.2‖ := by
    change ‖p.1+z-(p.2+z)‖=_
    rw [add_sub_add_right_eq_sub]
  unfold pairExtendedVariance evariance
  rw [he,integral_map_equiv,lintegral_map_equiv]
  simp only [hnorm]

/-- Null changes and translations of a fixed-volume witness preserve the
actual extended pair-distance variance, even without finite second moments
on other competitors. -/
theorem translated_fixedValue (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (S T : Set E) (hT : (volume : Measure E) T=v) (z : E)
    (h : S =ᵐ[(volume : Measure E)] (fun x : E=>x-z) ⁻¹' T) :
    pairExtendedVariance (fixedUniform v S)=pairExtendedVariance (fixedUniform v T) := by
  let _ := fixedUniform_probability v hv hvt T hT
  rw [fixedUniform_congr v h,←fixedUniform_translate v T z,pairExtendedVariance_map_translate]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem squaredShell_zero_eq_closedBall (r:ℝ) (hr:0≤r) :
    squaredShell (E:=E) 0 (r^2)=closedBall (0:E) r := by
  ext x
  change (0≤‖x‖^2 ∧ ‖x‖^2≤r^2) ↔ dist x 0≤r
  rw [dist_zero_right]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) h 2⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem translated_closedBall_preimage (z:E) (r:ℝ) :
    (fun x : E=>x-z) ⁻¹' closedBall (0:E) r=closedBall z r := by
  ext x
  simp only [Set.mem_preimage,mem_closedBall,dist_eq_norm,sub_zero]

/-- Common actual Borel optimizer classification; a,b are squared
inner/outer radii. In dimension d≤4, a=0; d≥5, a>0. This combines the
native ball and shell theorems without changing their variance convention. -/
def CanonicalShapeAt (v : ℝ≥0∞) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
    (a=0 ↔ Module.finrank ℝ E ≤ 4) ∧
    fixedCompetitor v (squaredShell (E:=E) a b) ∧
    (∀ S : Set E, MeasurableSet S → (volume : Measure E) S=v →
      pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b))≤
        pairExtendedVariance (fixedUniform v S)) ∧
    (∀ S : Set E, MeasurableSet S → (volume : Measure E) S=v →
      ((∀ T : Set E, MeasurableSet T → (volume : Measure E) T=v →
        pairExtendedVariance (fixedUniform v S)≤pairExtendedVariance (fixedUniform v T)) ↔
        ∃ z:E, S=ᵐ[(volume : Measure E)] (fun x : E=>x-z) ⁻¹' squaredShell a b)) ∧
    (∀ S : Set E, MeasurableSet S → (volume : Measure E) S=v →
      (5≤Module.finrank ℝ E) →
      (∀ T : Set E, MeasurableSet T → (volume : Measure E) T=v →
        pairExtendedVariance (fixedUniform v S)≤pairExtendedVariance (fixedUniform v T)) →
      ∀ K : Set E, Convex ℝ K → ¬ (K=ᵐ[(volume : Measure E)] S))

/-- A single master conclusion, conditional ONLY on the indicated
dimension-appropriate actual canonical native theorem. This is an assembly
interface, not a claim that all native source modules have been imported. -/
theorem canonicalShapeAt_of_dimension_cases (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hl : Module.finrank ℝ E ≤4 → CanonicalBallAt (E:=E) v)
    (hh : 5≤Module.finrank ℝ E → CanonicalShellAt (E:=E) v) :
    CanonicalShapeAt (E:=E) v := by
  by_cases hd : Module.finrank ℝ E≤4
  · obtain ⟨r,hr,hB,hmin,hclass⟩ := hl hd
    have hEq := squaredShell_zero_eq_closedBall (E:=E) r hr.le
    refine ⟨0,r^2,le_rfl,sq_pos_of_pos hr,by simp [hd],hEq.symm ▸ hB,?_,?_,?_⟩
    · intro S hS hSv
      rw [hEq]
      exact hmin S hS hSv
    · intro S hS hSv
      rw [hclass S hS hSv,hEq]
      simp_rw [translated_closedBall_preimage]
    · intro S hS hSv hd' hopt K hK
      omega
  · have hd' : 5≤Module.finrank ℝ E := by omega
    obtain ⟨a,b,ha,hab,hB,hmin,hclass⟩ := hh hd'
    refine ⟨a,b,ha.le,hab,by simp [ha.ne',hd],hB,hmin,?_,?_⟩
    · intro S hS hSv
      constructor
      · intro hopt
        exact (hclass S hS hSv hopt).1
      · rintro ⟨z,hz⟩ T hT hTv
        rw [translated_fixedValue v hv hvt S (squaredShell a b) hB.2.1 z hz]
        exact hmin T hT hTv
    · intro S hS hSv _ hopt
      exact (hclass S hS hSv hopt).2

#print axioms translated_fixedValue
#print axioms canonicalShapeAt_of_dimension_cases
end ShellCanonicalIso
