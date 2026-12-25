/- SPDX-License-Identifier: MIT -/
import SolidAngleVolumeLimitActual
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Full unit-ball sector over all genuine missing directions, no
orientation restriction. -/
def totalNegativeRayCone (C:Set E) (h τ:ℝ) : Set E :=
  {x|x∈closedBall 0 1 ∧ x≠0 ∧ (1-τ*h)•rayDirection x∉C}

def normalizedTotalNegativeRayConeVolume (C:Set E) (e:E) (h τ:ℝ) : ℝ :=
  (volume:Measure E).real (totalNegativeRayCone C h τ) /
    ((Real.sqrt h)^Module.finrank ℝ ((ℝ∙e)ᗮ) *
      (volume:Measure ((ℝ∙e)ᗮ)).real (closedBall 0 1))

theorem measurableSet_totalNegativeRayCone {C:Set E} (hC:IsClosed C) (h τ:ℝ) :
    MeasurableSet (totalNegativeRayCone C h τ) := by
  have hD : Measurable (rayDirection:E→E) := measurable_rayDirection
  have hQ : Measurable (fun x:E=>(1-τ*h)•rayDirection x) := measurable_const.smul hD
  have hB : MeasurableSet {x:E|(1-τ*h)•rayDirection x∉C} := hQ hC.isOpen_compl.measurableSet
  exact isClosed_closedBall.measurableSet.inter ((measurableSet_singleton (0:E)).compl.inter hB)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rayDirection_neg_eq (x:E) : rayDirection (-x)=-rayDirection x := by
  unfold rayDirection
  rw [norm_neg,smul_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem positive_inner_of_short_unit_chord {e f:E} (he:‖e‖=1) (hf:‖f‖=1)
    (h:‖e-f‖<1) : 0<⟪f,e⟫_ℝ := by
  have H := (sq_lt_sq₀ (norm_nonneg (e-f)) (show (0:ℝ)≤1 by norm_num)).2 h
  rw [norm_sub_sq_real,he,hf] at H
  rw [real_inner_comm]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Under one-sided orientation of every true missing unit direction,
the full and oriented cone sets agree exactly. -/
theorem totalNegativeRayCone_eq_oriented (C:Set E) (e:E) (h τ:ℝ)
    (hOr:∀ f:E,‖f‖=1→(1-τ*h)•f∉C→0≤⟪f,e⟫_ℝ) :
    totalNegativeRayCone C h τ=actualNegativeRayCone C e h τ := by
  ext x
  constructor
  · rintro ⟨hx,hx0,hm⟩
    exact ⟨hx,hx0,hOr _ (rayDirection_norm_eq_one hx0) hm,hm⟩
  · rintro ⟨hx,hx0,_,hm⟩
    exact ⟨hx,hx0,hm⟩

/-- For a symmetric body with no equatorial missing directions, the full
unit-ball sector is the disjoint union of an oriented sector and its
negative, hence has exactly twice its ambient Haar volume. -/
theorem totalNegativeRayCone_real_volume_eq_twice (C:Set E) (hC:IsClosed C)
    (hSym:originSymmetric C) (e:E) (h τ:ℝ)
    (hNoEq:∀ f:E,‖f‖=1→(1-τ*h)•f∉C→⟪f,e⟫_ℝ≠0) :
    (volume:Measure E).real (totalNegativeRayCone C h τ)=
      2*(volume:Measure E).real (actualNegativeRayCone C e h τ) := by
  let S := actualNegativeRayCone C e h τ
  let N : Set E := (fun x:E=>-x) ⁻¹' S
  have hUnion : totalNegativeRayCone C h τ=S∪N := by
    ext x
    constructor
    · rintro ⟨hx,hx0,hm⟩
      by_cases hdot:0≤⟪rayDirection x,e⟫_ℝ
      · exact Or.inl ⟨hx,hx0,hdot,hm⟩
      · right
        change -x∈S
        have hx' : -x∈closedBall (0:E) 1 := by simpa [mem_closedBall,dist_zero_right] using hx
        have hdot' : 0≤⟪rayDirection (-x),e⟫_ℝ := by
          rw [rayDirection_neg_eq,inner_neg_left]
          linarith only [lt_of_not_ge hdot]
        refine ⟨hx',neg_ne_zero.mpr hx0,hdot',?_⟩
        intro hmem
        have hNeg := hSym _ hmem
        rw [rayDirection_neg_eq,smul_neg,neg_neg] at hNeg
        exact hm hNeg
    · rintro (hx|hx)
      · exact ⟨hx.1,hx.2.1,hx.2.2.2⟩
      · change -x∈S at hx
        have hx' : x∈closedBall (0:E) 1 := by simpa [mem_closedBall,dist_zero_right] using hx.1
        refine ⟨hx',neg_ne_zero.mp hx.2.1,?_⟩
        intro hmem
        have hNeg := hSym _ hmem
        rw [←smul_neg,←rayDirection_neg_eq] at hNeg
        exact hx.2.2.2 hNeg
  have hDisj : Disjoint S N := by
    rw [Set.disjoint_left]
    intro x hx hn
    change -x∈S at hn
    have hdot := hx.2.2.1
    have hdotN := hn.2.2.1
    rw [rayDirection_neg_eq,inner_neg_left] at hdotN
    exact hNoEq _ (rayDirection_norm_eq_one hx.2.1) hx.2.2.2 (by linarith)
  have hMS : MeasurableSet S := measurableSet_actualNegativeRayCone hC e h τ
  have hMN : MeasurableSet N := measurable_neg hMS
  have hFin : (volume:Measure E) S≠∞ := by
    have hsub : S⊆closedBall (0:E) 1 := fun x hx=>hx.1
    exact measure_ne_top_of_subset hsub measure_closedBall_lt_top.ne
  have hVN : (volume:Measure E) N=(volume:Measure E) S := by
    unfold N
    rw [←Measure.map_apply measurable_neg hMS,Measure.map_neg_eq_self]
  rw [hUnion,measureReal_def,measure_union hDisj hMN,hVN,ENNReal.toReal_add hFin hFin,measureReal_def]
  ring

end SharpMomentGeometry
#print axioms SharpMomentGeometry.measurableSet_totalNegativeRayCone
#print axioms SharpMomentGeometry.rayDirection_neg_eq
#print axioms SharpMomentGeometry.positive_inner_of_short_unit_chord
#print axioms SharpMomentGeometry.totalNegativeRayCone_eq_oriented
#print axioms SharpMomentGeometry.totalNegativeRayCone_real_volume_eq_twice
