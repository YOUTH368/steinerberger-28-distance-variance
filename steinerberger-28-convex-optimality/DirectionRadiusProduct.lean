import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open Set Metric MeasureTheory
open scoped ENNReal Pointwise

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Homothetic radial sectors have the expected volume scaling, no smooth coordinate proof needed. -/
theorem volume_sector_smul_closedBall (A : Set E)
    (hA : ∀ (x : E) (t : ℝ), 0 < t → (t • x ∈ A ↔ x ∈ A))
    (R t : ℝ) (ht : 0 < t) :
    volume (A ∩ closedBall (0 : E) (t * R)) =
      ENNReal.ofReal (t ^ Module.finrank ℝ E) * volume (A ∩ closedBall (0 : E) R) := by
  have hset : A ∩ closedBall (0 : E) (t * R) = t • (A ∩ closedBall (0 : E) R) := by
    ext x
    constructor
    · rintro ⟨hxA, hxB⟩
      refine ⟨t⁻¹ • x, ⟨(hA x _ (inv_pos.mpr ht)).2 hxA, ?_⟩, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ht)]
        rw [mem_closedBall, dist_zero_right] at hxB
        calc
          t⁻¹ * ‖x‖ ≤ t⁻¹ * (t * R) := mul_le_mul_of_nonneg_left hxB (inv_nonneg.mpr ht.le)
          _ = R := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      · change t • (t⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
      refine ⟨(hA y t ht).2 hyA, ?_⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      rw [mem_closedBall, dist_zero_right] at hyB
      exact mul_le_mul_of_nonneg_left hyB ht.le
  rw [hset, Measure.addHaar_smul_of_nonneg volume ht.le]

noncomputable def rayDirection (x : E) : E := ‖x‖⁻¹ • x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rayDirection_pos_smul (x : E) (t : ℝ) (ht : 0 < t) :
    rayDirection (t • x) = rayDirection x := by
  unfold rayDirection
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

theorem measurable_rayDirection : Measurable (rayDirection : E → E) := by
  unfold rayDirection
  fun_prop

theorem volume_direction_sector_closedBall (S : Set E) (r : ℝ) (hr : 0 < r) :
    volume (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) *
        volume (rayDirection ⁻¹' S ∩ closedBall (0 : E) 1) := by
  have hcone : ∀ (x : E) (t : ℝ), 0 < t →
      (t • x ∈ rayDirection ⁻¹' S ↔ x ∈ rayDirection ⁻¹' S) := by
    intro x t ht
    exact Eq.to_iff (congrArg (· ∈ S) (rayDirection_pos_smul x t ht))
  simpa using volume_sector_smul_closedBall (rayDirection ⁻¹' S) hcone 1 r hr

/-- Exact CDF of the radius on a directional event under normalized unit-ball volume. -/
theorem cap_unitBall_direction_radius_le (c : ℝ≥0∞) (S : Set E)
    (hS : MeasurableSet S) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ((c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
      (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) *
        ((c • (volume : Measure E)).restrict (closedBall (0 : E) 1)) (rayDirection ⁻¹' S) := by
  have hpre := measurable_rayDirection hS
  rw [Measure.restrict_apply (hpre.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hpre]
  have hsub : rayDirection ⁻¹' S ∩ closedBall (0 : E) r ⊆ closedBall (0 : E) 1 :=
    inter_subset_right.trans (closedBall_subset_closedBall hr1)
  rw [inter_eq_left.mpr hsub]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [volume_direction_sector_closedBall S r hr, mul_left_comm]

end ConvexDistancePolar


#print axioms ConvexDistancePolar.volume_sector_smul_closedBall
#print axioms ConvexDistancePolar.rayDirection_pos_smul
#print axioms ConvexDistancePolar.volume_direction_sector_closedBall
#print axioms ConvexDistancePolar.cap_unitBall_direction_radius_le

namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact independence of ray direction and radius under normalized uniform volume on the unit ball. -/
theorem unitBall_direction_radius_map_prod (c : ℝ≥0∞)
    (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0) :
    μ.map (fun x => (rayDirection x, ‖x‖)) =
      (μ.map rayDirection).prod (μ.map (fun x : E => ‖x‖)) := by
  have hd : Measurable (rayDirection : E → E) := measurable_rayDirection
  have hn : Measurable (fun x : E => ‖x‖) := continuous_norm.measurable
  have hpair : Measurable (fun x : E => (rayDirection x, ‖x‖)) := hd.prodMk hn
  have hcut (r : ℝ) : (fun x : E => ‖x‖) ⁻¹' Iic r = closedBall (0 : E) r := by
    ext x
    simp [dist_zero_right]
  have hfactor (S : Set E) (hS : MeasurableSet S) (r : ℝ) :
      μ (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
        μ (rayDirection ⁻¹' S) * μ (closedBall (0 : E) r) := by
    by_cases hr : 0 < r
    · by_cases hr1 : r ≤ 1
      · have hs := cap_unitBall_direction_radius_le c S hS r hr hr1
        have hu := cap_unitBall_direction_radius_le c (univ : Set E) MeasurableSet.univ r hr hr1
        rw [← hμ] at hs hu
        simp only [preimage_univ, univ_inter, measure_univ, mul_one] at hu
        rw [hs, hu, mul_comm]
      · have hsub : closedBall (0 : E) 1 ⊆ closedBall (0 : E) r :=
          closedBall_subset_closedBall (le_of_not_ge hr1)
        have hball : μ (closedBall (0 : E) r) = 1 := by
          have hmass : μ (closedBall (0 : E) r) = μ univ := by
            rw [hμ, Measure.restrict_apply isClosed_closedBall.measurableSet,
              Measure.restrict_apply_univ, inter_eq_right.mpr hsub]
          rw [hmass, measure_univ]
        have hse : μ (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
            μ (rayDirection ⁻¹' S) := by
          rw [hμ, Measure.restrict_apply ((hd hS).inter isClosed_closedBall.measurableSet),
            Measure.restrict_apply (hd hS), inter_assoc, inter_eq_right.mpr hsub]
        rw [hse, hball, mul_one]
    · have hnull : μ (closedBall (0 : E) r) = 0 := by
        apply le_antisymm _ bot_le
        exact (measure_mono (closedBall_subset_closedBall (le_of_not_gt hr))).trans
          (by simpa using hzero.le)
      have hleft : μ (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) = 0 :=
        le_antisymm ((measure_mono inter_subset_right).trans hnull.le) bot_le
      rw [hleft, hnull, mul_zero]
  apply Measure.ext_prod
  intro S T hS hT
  let ν := (μ.restrict (rayDirection ⁻¹' S)).map (fun x : E => ‖x‖)
  let ξ := μ (rayDirection ⁻¹' S) • μ.map (fun x : E => ‖x‖)
  have hνξ : ν = ξ := by
    apply Measure.ext_of_Iic
    intro r
    dsimp only [ν, ξ]
    rw [Measure.map_apply hn measurableSet_Iic, hcut, Measure.restrict_apply
      isClosed_closedBall.measurableSet, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hn measurableSet_Iic, hcut, inter_comm]
    exact hfactor S hS r
  have hνT := congrArg (fun m : Measure ℝ => m T) hνξ
  dsimp only [ν, ξ] at hνT
  rw [Measure.map_apply hn hT, Measure.restrict_apply (hn hT), Measure.smul_apply,
    smul_eq_mul, Measure.map_apply hn hT, inter_comm] at hνT
  rw [Measure.map_apply hpair (hS.prod hT), Measure.prod_prod,
    Measure.map_apply hd hS, Measure.map_apply hn hT]
  exact hνT

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBall_direction_radius_map_prod
