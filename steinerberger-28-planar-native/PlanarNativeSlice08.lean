import PlanarNativeSlice07

set_option warningAsError true
namespace NativeLow
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
open MeasureTheory Set
open Filter ProbabilityTheory
open scoped Topology
open MeasureTheory Set Metric
open scoped ENNReal
open scoped Laplacian Topology ENNReal
open MeasureTheory Set Metric Filter
open scoped ENNReal Laplacian Topology
open MeasureTheory ComplexConjugate Finset
open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

theorem planar_reference_mean_lower :
    let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
    (17/20 : ℝ) ≤ innerSpaceMean ν ν := by
  let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
  have hEq : ν = PlanarDiskMoments.uniformDisk := by
    unfold ν PlanarDiskMoments.uniformDisk PlanarDiskMoments.diskV PlanarDiskMoments.disk
    rw [Measure.restrict_smul, closedDisk_restrict_eq_open]
  change (17/20 : ℝ) ≤ innerSpaceMean ν ν
  rw [hEq]
  unfold innerSpaceMean
  linarith only [PlanarDiskMoments.actual_planar_disk_mean_lower]

theorem planar_normalized_disk_optimality
    {α : Measure ℂ} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ))
    (h₂ : Integrable (fun z : ℂ => ‖z‖^2) α) :
    let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α.map (fun z : ℂ => -(∫ x : ℂ, x ∂α) + z) = ν) :=
    planar_normalized_disk_optimality_of_mean_lower hc h₂ planar_reference_mean_lower

end VarianceCut
#print axioms VarianceCut.planar_normalized_disk_optimality

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

section Dilate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pairDistanceVariance_map_positive_smul (α : Measure E) [IsProbabilityMeasure α]
    {t : ℝ} (ht : 0 < t) :
    pairDistanceVariance (α.map (fun z : E => t • z)) = t^2 * pairDistanceVariance α := by
  let g (z : E) := t • z
  have hg : Measurable g := (continuous_const.smul continuous_id).measurable
  have hg₂ := (hg.prodMap hg).aemeasurable (μ := α.prod α)
  have hdist : ∀ p : E × E, ‖g p.1 - g p.2‖ = t*‖p.1-p.2‖ := by
    intro p
    dsimp [g]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  change pairDistanceVariance (α.map g) = _
  unfold pairDistanceVariance innerSpaceMean
  rw [Measure.map_prod_map α α hg hg, integral_map hg₂ (by fun_prop), integral_map hg₂ (by fun_prop)]
  change (∫ p : E × E, ‖g p.1-g p.2‖^2 ∂α.prod α) -
    (∫ p : E × E, ‖g p.1-g p.2‖ ∂α.prod α)^2 =
   t^2 * ((∫ p : E × E, ‖p.1-p.2‖^2 ∂α.prod α) -
    (∫ p : E × E, ‖p.1-p.2‖ ∂α.prod α)^2)
  simp_rw [hdist, mul_pow, MeasureTheory.integral_const_mul]
  ring

theorem finite_second_moment_map_positive_smul (α : Measure E) {t : ℝ} (ht : 0 < t)
    (h₂ : Integrable (fun z : E => ‖z‖^2) α) :
    Integrable (fun z : E => ‖z‖^2) (α.map (fun z : E => t • z)) := by
  have hg : Measurable (fun z : E => t • z) := (continuous_const.smul continuous_id).measurable
  apply (integrable_map_measure (by fun_prop) hg.aemeasurable).2
  change Integrable (fun z : E => ‖t • z‖^2) α
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow] using h₂.const_mul (t^2)

end Dilate

theorem planar_map_radius_to_unit_cap {r : ℝ} (hr : 0 < r) :
    (((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).map
      (fun z : ℂ => r⁻¹ • z)) =
     (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ) := by
  rw [Measure.map_smul, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
    Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg _), smul_smul]
  have hprod : (ENNReal.ofReal (Real.pi*r^2))⁻¹ * ENNReal.ofReal (r^2) =
      (ENNReal.ofReal Real.pi)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (show 0 < Real.pi*r^2 by positivity),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (show 0 ≤ Real.pi*r^2 by positivity)),
      ← ENNReal.ofReal_inv_of_pos Real.pi_pos]
    congr 1
    field_simp [hr.ne', Real.pi_ne_zero]
  rw [hprod]

theorem planar_map_radius_to_unit_disk {r : ℝ} (hr : 0 < r) :
    ((((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict
      (closedBall 0 r)).map (fun z : ℂ => r⁻¹ • z)) =
     ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1) := by
  let g (z : ℂ) := r⁻¹ • z
  let ω := (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)
  let ω' := (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' (closedBall (0:ℂ) 1) = closedBall (0:ℂ) r := by
    ext z
    change dist (g z) 0 ≤ 1 ↔ dist z 0 ≤ r
    rw [dist_zero_right, dist_zero_right]
    change ‖(r⁻¹:ℝ) • z‖ ≤ 1 ↔ ‖z‖ ≤ r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    constructor
    · intro h
      simpa only [one_mul] using (div_le_iff₀ hr).mp h
    · intro h
      apply (div_le_iff₀ hr).mpr
      simpa only [one_mul] using h
  change (ω.restrict (closedBall 0 r)).map g = ω'.restrict (closedBall 0 1)
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU, ← hpre,
    ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isClosed_closedBall.measurableSet)]
  rw [show ω.map g = ω' from planar_map_radius_to_unit_cap hr]

end VarianceCut
#print axioms VarianceCut.pairDistanceVariance_map_positive_smul
#print axioms VarianceCut.planar_map_radius_to_unit_disk

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

theorem planar_disk_radius_transfer
    (hcore : ∀ {α : Measure ℂ} [IsProbabilityMeasure α],
      α ≤ (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ) →
      Integrable (fun z : ℂ => ‖z‖^2) α →
      let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
      pairDistanceVariance ν ≤ pairDistanceVariance α ∧
        (pairDistanceVariance ν = pairDistanceVariance α ↔
          α.map (fun z : ℂ => -(∫ x : ℂ, x ∂α) + z) = ν))
    {r : ℝ} (hr : 0 < r) {α : Measure ℂ} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ))
    (h₂ : Integrable (fun z : ℂ => ‖z‖^2) α) :
    let ν := ((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r)
    let ν₁ := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
    let α₁ := α.map (fun z : ℂ => r⁻¹ • z)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α₁.map (fun z : ℂ => -(∫ x : ℂ, x ∂α₁) + z) = ν₁) := by
  let ν := ((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r)
  let ν₁ := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
  let g (z : ℂ) := r⁻¹ • z
  let α₁ := α.map g
  have hmap : ν.map g = ν₁ := planar_map_radius_to_unit_disk hr
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure α₁ := α.isProbabilityMeasure_map hg.aemeasurable
  let _ : IsProbabilityMeasure ν := by
    have hp := planar_normalized_disk_probability.measure_univ
    change ν₁ univ = 1 at hp
    rw [← hmap, Measure.map_apply hg MeasurableSet.univ, preimage_univ] at hp
    exact ⟨hp⟩
  have hcap : α₁ ≤ (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ) :=
    (Measure.map_mono hc hg).trans_eq (planar_map_radius_to_unit_cap hr)
  have h₂' : Integrable (fun z : ℂ => ‖z‖^2) α₁ :=
    finite_second_moment_map_positive_smul α (inv_pos.mpr hr) h₂
  have hαv : pairDistanceVariance α₁ = r⁻¹^2 * pairDistanceVariance α :=
    pairDistanceVariance_map_positive_smul α (inv_pos.mpr hr)
  have hνv : pairDistanceVariance ν₁ = r⁻¹^2 * pairDistanceVariance ν := by
    rw [← hmap]
    exact pairDistanceVariance_map_positive_smul ν (inv_pos.mpr hr)
  have hp : 0 < r⁻¹^2 := by positivity
  have opt := hcore hcap h₂'
  change (pairDistanceVariance ν₁ ≤ pairDistanceVariance α₁) ∧
    (pairDistanceVariance ν₁ = pairDistanceVariance α₁ ↔
      α₁.map (fun z : ℂ => -(∫ x : ℂ, x ∂α₁) + z) = ν₁) at opt
  rw [hνv, hαv] at opt
  change (pairDistanceVariance ν ≤ pairDistanceVariance α) ∧
    (pairDistanceVariance ν = pairDistanceVariance α ↔
      α₁.map (fun z : ℂ => -(∫ x : ℂ, x ∂α₁) + z) = ν₁)
  refine ⟨le_of_mul_le_mul_left opt.1 hp, ?_⟩
  rw [← opt.2]
  exact ⟨fun h => congrArg (fun t : ℝ => r⁻¹^2*t) h, mul_left_cancel₀ hp.ne'⟩

end VarianceCut
#print axioms VarianceCut.planar_disk_radius_transfer

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

/-- At every positive radius, the disk minimizes pair-distance variance in the
corresponding planar capped probability class. Equality means the normalized
competitor is the unit disk after centering. -/
theorem planar_disk_optimality_at_radius
    {r : ℝ} (hr : 0 < r) {α : Measure ℂ} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ))
    (h₂ : Integrable (fun z : ℂ => ‖z‖^2) α) :
    let ν := ((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r)
    let ν₁ := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
    let α₁ := α.map (fun z : ℂ => r⁻¹ • z)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α₁.map (fun z : ℂ => -(∫ x : ℂ, x ∂α₁) + z) = ν₁) :=
  planar_disk_radius_transfer (fun {_} [_] => planar_normalized_disk_optimality) hr hc h₂

end VarianceCut
#print axioms VarianceCut.planar_disk_optimality_at_radius

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

noncomputable def planarUniformOn (S : Set ℂ) : Measure ℂ :=
  ((volume : Measure ℂ) S)⁻¹ • (volume : Measure ℂ).restrict S

theorem planarUniformOn_probability (S : Set ℂ)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞) :
    IsProbabilityMeasure (planarUniformOn S) := by
  constructor
  rw [planarUniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hS0 hST

theorem planar_uniform_set_to_radius
    (hcore : ∀ {r : ℝ}, 0 < r → ∀ {α : Measure ℂ} [IsProbabilityMeasure α],
      α ≤ (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ) →
      Integrable (fun z : ℂ => ‖z‖^2) α →
      pairDistanceVariance (((ENNReal.ofReal (Real.pi*r^2))⁻¹ •
        (volume : Measure ℂ)).restrict (closedBall 0 r)) ≤ pairDistanceVariance α)
    (S : Set ℂ) (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞)
    (hS₂ : Integrable (fun z : ℂ => ‖z‖^2) ((volume : Measure ℂ).restrict S)) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    pairDistanceVariance (planarUniformOn (closedBall 0 r)) ≤
      pairDistanceVariance (planarUniformOn S) := by
  let v := (volume : Measure ℂ) S
  let r := Real.sqrt (v.toReal / Real.pi)
  have h0 : 0 < v.toReal := ENNReal.toReal_pos hS0 hST
  have hq : 0 < v.toReal / Real.pi := div_pos h0 Real.pi_pos
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hrv : Real.pi*r^2 = v.toReal := by
    unfold r
    rw [Real.sq_sqrt hq.le]
    field_simp [Real.pi_ne_zero]
  have hVr : ENNReal.ofReal (Real.pi*r^2) = v := by
    rw [hrv, ENNReal.ofReal_toReal hST]
  have hdvol : (volume : Measure ℂ) (closedBall 0 r) = v := by
    rw [Measure.addHaar_closedBall' volume 0 hr.le, Complex.finrank_real_complex,
      planar_closed_unit_disk_volume, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm, hVr]
  let _ := planarUniformOn_probability S hS0 hST
  have hcap : planarUniformOn S ≤ (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ) := by
    rw [planarUniformOn, hVr]
    gcongr
    exact Measure.restrict_le_self
  have h₂ : Integrable (fun z : ℂ => ‖z‖^2) (planarUniformOn S) :=
    hS₂.smul_measure (ENNReal.inv_ne_top.mpr hS0)
  have h := hcore hr hcap h₂
  change pairDistanceVariance (planarUniformOn (closedBall 0 r)) ≤
    pairDistanceVariance (planarUniformOn S)
  rwa [planarUniformOn, hdvol, ← hVr, ← Measure.restrict_smul]

end VarianceCut

open MeasureTheory Set Metric
namespace VarianceCut

/-- Among bounded planar regions of given positive area, the equal-area disk
minimizes the variance of the distance between two independent uniform points. -/
theorem planar_bounded_set_disk_variance (S : Set ℂ)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hbounded : Bornology.IsBounded S) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    pairDistanceVariance (planarUniformOn (closedBall 0 r)) ≤
      pairDistanceVariance (planarUniformOn S) := by
  obtain ⟨R,hR⟩ := hbounded.subset_closedBall (0:ℂ)
  have hST := ne_of_lt ((measure_mono hR).trans_lt measure_closedBall_lt_top :
    (volume : Measure ℂ) S < ⊤)
  have hi : Integrable (fun z : ℂ => ‖z‖^2) ((volume : Measure ℂ).restrict S) := by
    have hh : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
    exact (hh.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  exact planar_uniform_set_to_radius
    (fun {r} hr {α} [_] hc h₂ => (planar_disk_optimality_at_radius (r := r) (α := α) hr hc h₂).1)
    S hS0 hST hi

end VarianceCut
#print axioms VarianceCut.planar_bounded_set_disk_variance

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

/-- Finite second moment of an independent pair distance implies finite
second moment of the law about the origin, with no bounded-support assumption. -/
theorem coordinate_second_moment_of_pair_second
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {α : Measure E} [IsProbabilityMeasure α]
    (h : Integrable (fun p : E × E => ‖p.1-p.2‖^2) (α.prod α)) :
    Integrable (fun z : E => ‖z‖^2) α := by
  obtain ⟨y,hy⟩ := h.prod_left_ae.exists
  apply ((hy.const_mul (2:ℝ)).add (integrable_const (2*‖y‖^2))).mono' (by fun_prop)
  refine Filter.Eventually.of_forall (fun z => ?_)
  change ‖‖z‖^2‖ ≤ 2*‖z-y‖^2+2*‖y‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hz : ‖z‖ ≤ ‖z-y‖+‖y‖ := by simpa using norm_add_le (z-y) y
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ ‖z-y‖+‖y‖+‖z‖ by positivity),
    sq_nonneg (‖z-y‖-‖y‖)]

end VarianceCut
#print axioms VarianceCut.coordinate_second_moment_of_pair_second

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

/-- The source-shaped planar result: every positive-finite-area region with a
finite pair-distance second moment has variance at least that of the equal-area disk.
No boundedness or coordinate-moment hypothesis is imposed on the region. -/
theorem planar_finite_area_set_disk_variance (S : Set ℂ)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞)
    (hpair : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2)
      ((planarUniformOn S).prod (planarUniformOn S))) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    pairDistanceVariance (planarUniformOn (closedBall 0 r)) ≤
      pairDistanceVariance (planarUniformOn S) := by
  let _ := planarUniformOn_probability S hS0 hST
  have hi := coordinate_second_moment_of_pair_second hpair
  unfold planarUniformOn at hi
  have hi' := (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hST)
    (ENNReal.inv_ne_top.mpr hS0)).mp hi
  exact planar_uniform_set_to_radius
    (fun {r} hr {α} [_] hc h₂ => (planar_disk_optimality_at_radius (r := r) (α := α) hr hc h₂).1)
    S hS0 hST hi'

/-- Extended variance convention: if pair-distance squared is not integrable,
the variance functional is assigned the value ∞, rather than using the
totalized real-valued Bochner integral outside its finite-moment domain. -/
noncomputable def extendedPairDistanceVariance (α : Measure ℂ) : ℝ≥0∞ := by
  classical
  exact if Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2) (α.prod α)
    then ENNReal.ofReal (pairDistanceVariance α) else ∞

theorem pair_second_moment_of_coordinate_second
    {α : Measure ℂ} [IsProbabilityMeasure α]
    (h₂ : Integrable (fun z : ℂ => ‖z‖^2) α) :
    Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2) (α.prod α) := by
  apply (((h₂.comp_fst α).const_mul (2:ℝ)).add
    ((h₂.comp_snd α).const_mul (2:ℝ))).mono' (by fun_prop)
  refine Filter.Eventually.of_forall (fun p => ?_)
  change ‖‖p.1-p.2‖^2‖ ≤ 2*‖p.1‖^2+2*‖p.2‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hz := norm_sub_le p.1 p.2
  nlinarith [mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ ‖p.1‖+‖p.2‖+‖p.1-p.2‖ by positivity), sq_nonneg (‖p.1‖-‖p.2‖)]

/-- Positive finite area is enough for the planar region comparison when the
variance is extended by ∞ outside its finite-moment domain. -/
theorem planar_finite_area_set_disk_extended_variance (S : Set ℂ)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    extendedPairDistanceVariance (planarUniformOn (closedBall 0 r)) ≤
      extendedPairDistanceVariance (planarUniformOn S) := by
  classical
  let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos (ENNReal.toReal_pos hS0 hST) Real.pi_pos)
  let B : Set ℂ := closedBall 0 r
  let ν := planarUniformOn B
  let α := planarUniformOn S
  change extendedPairDistanceVariance ν ≤ extendedPairDistanceVariance α
  by_cases hpair : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2) (α.prod α)
  · have hB0 : (volume : Measure ℂ) B ≠ 0 := (Metric.measure_closedBall_pos volume _ hr).ne'
    have hBT : (volume : Measure ℂ) B ≠ ∞ := measure_closedBall_lt_top.ne
    let _ : IsProbabilityMeasure ν := planarUniformOn_probability B hB0 hBT
    have hB₂ : Integrable (fun z : ℂ => ‖z‖^2) ((volume : Measure ℂ).restrict B) := by
      have hC : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
      exact hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
    have hν₂ : Integrable (fun z : ℂ => ‖z‖^2) ν := hB₂.smul_measure (ENNReal.inv_ne_top.mpr hB0)
    have hνp := pair_second_moment_of_coordinate_second hν₂
    simp only [extendedPairDistanceVariance, if_pos hνp, if_pos hpair]
    exact ENNReal.ofReal_le_ofReal (planar_finite_area_set_disk_variance S hS0 hST hpair)
  · simp [extendedPairDistanceVariance, hpair]

end VarianceCut
#print axioms VarianceCut.planar_finite_area_set_disk_variance
#print axioms VarianceCut.planar_finite_area_set_disk_extended_variance

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

theorem restrict_eq_restrict_measurable_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    μ.restrict S = μ.restrict T ↔ S =ᵐ[μ] T := by
  refine ⟨?_, Measure.restrict_congr_set⟩
  intro e
  rw [ae_eq_set]
  constructor
  · have h := congrArg (fun (ν : Measure X) => ν (S \ T)) e
    rw [Measure.restrict_apply (hS.diff hT), Measure.restrict_apply (hS.diff hT)] at h
    have h₁ : (S \ T) ∩ S = S \ T := inter_eq_left.mpr sdiff_subset
    have h₂ : (S \ T) ∩ T = ∅ := by ext x; simp
    simpa only [h₁,h₂,measure_empty] using h
  · have h := congrArg (fun (ν : Measure X) => ν (T \ S)) e.symm
    rw [Measure.restrict_apply (hT.diff hS), Measure.restrict_apply (hT.diff hS)] at h
    have h₁ : (T \ S) ∩ T = T \ S := inter_eq_left.mpr sdiff_subset
    have h₂ : (T \ S) ∩ S = ∅ := by ext x; simp
    simpa only [h₁,h₂,measure_empty] using h

theorem planarUniformOn_ae_eq {S T : Set ℂ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hv : (volume : Measure ℂ) S = volume T)
    (h0 : (volume : Measure ℂ) S ≠ 0) (ht : (volume : Measure ℂ) S ≠ ∞) :
    planarUniformOn S = planarUniformOn T ↔ S =ᵐ[(volume : Measure ℂ)] T := by
  unfold planarUniformOn
  rw [← hv, ← restrict_eq_restrict_measurable_iff hS hT]
  refine ⟨?_, fun e => by rw [e]⟩
  intro e
  have h := congrArg (fun (ν : Measure ℂ) => (volume S : ℝ≥0∞) • ν) e
  simpa only [smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul] using h

theorem planarUniformOn_closedBall_map_add_left (a : ℂ) (r : ℝ) :
    (planarUniformOn (closedBall 0 r)).map (fun z : ℂ => a + z) =
      planarUniformOn (closedBall a r) := by
  let g (z : ℂ) := a + z
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' closedBall a r = closedBall 0 r := by
    ext z
    change dist (a+z) a ≤ r ↔ dist z 0 ≤ r
    simp
  have hmap : (volume : Measure ℂ).map g = volume :=
    (measurePreserving_add_left volume a).map_eq
  have hvol : (volume : Measure ℂ) (closedBall a r) = volume (closedBall (0:ℂ) r) := by
    calc
      _ = ((volume : Measure ℂ).map g) (closedBall a r) := by rw [hmap]
      _ = _ := by rw [Measure.map_apply hg isClosed_closedBall.measurableSet, hpre]
  unfold planarUniformOn
  rw [hvol, Measure.map_smul]
  congr 1
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU,
    ← hpre, ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isClosed_closedBall.measurableSet),
    hmap]

end VarianceCut
#print axioms VarianceCut.planarUniformOn_ae_eq
#print axioms VarianceCut.planarUniformOn_closedBall_map_add_left

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

/-- Equality at the planar optimum is precisely agreement almost everywhere
with a translated disk of the same area, in the finite-moment case. -/
theorem planar_finite_area_set_disk_variance_eq_iff (S : Set ℂ) (hS : MeasurableSet S)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞)
    (hpair : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2)
      ((planarUniformOn S).prod (planarUniformOn S))) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    pairDistanceVariance (planarUniformOn (closedBall 0 r)) =
      pairDistanceVariance (planarUniformOn S) ↔
    ∃ a : ℂ, S =ᵐ[(volume : Measure ℂ)] closedBall a r := by
  let v := (volume : Measure ℂ) S
  let r := Real.sqrt (v.toReal / Real.pi)
  have hq : 0 < v.toReal / Real.pi := div_pos (ENNReal.toReal_pos hS0 hST) Real.pi_pos
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hrv : Real.pi*r^2 = v.toReal := by
    unfold r
    rw [Real.sq_sqrt hq.le]
    field_simp [Real.pi_ne_zero]
  have hVr : ENNReal.ofReal (Real.pi*r^2) = v := by
    rw [hrv, ENNReal.ofReal_toReal hST]
  have hvol (a : ℂ) : (volume : Measure ℂ) (closedBall a r) = v := by
    rw [Measure.addHaar_closedBall' volume a hr.le, Complex.finrank_real_complex,
      planar_closed_unit_disk_volume, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm, hVr]
  let α := planarUniformOn S
  let ν := planarUniformOn (closedBall 0 r)
  let g (z : ℂ) := r⁻¹ • z
  let h (z : ℂ) := r • z
  have hg : Measurable g := by unfold g; fun_prop
  have hh : Measurable h := by unfold h; fun_prop
  let μ := α.map g
  let m : ℂ := ∫ x : ℂ, x ∂μ
  let _ : IsProbabilityMeasure α := planarUniformOn_probability S hS0 hST
  let _ : IsProbabilityMeasure ν := planarUniformOn_probability _
    (by rw [hvol]; exact hS0) (by rw [hvol]; exact hST)
  have hcap : α ≤ (ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ) := by
    change planarUniformOn S ≤ _
    rw [planarUniformOn, hVr]
    gcongr
    exact Measure.restrict_le_self
  have h₂ : Integrable (fun z : ℂ => ‖z‖^2) α := coordinate_second_moment_of_pair_second hpair
  have hν : ν = ((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r) := by
    change planarUniformOn (closedBall 0 r) = _
    rw [planarUniformOn, hvol, hVr, Measure.restrict_smul]
  have hu := planar_map_radius_to_unit_disk hr
  change (((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r)).map g = _ at hu
  rw [← hν] at hu
  have he := (planar_disk_optimality_at_radius (r := r) hr hcap h₂).2
  change pairDistanceVariance
      (((ENNReal.ofReal (Real.pi*r^2))⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 r))
        = pairDistanceVariance α ↔ μ.map (fun z : ℂ => -m + z) = _ at he
  rw [← hν, ← hu] at he
  have hcomp : h ∘ g = id := by
    funext z
    change r • (r⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hmap (ρ : Measure ℂ) : (ρ.map g).map h = ρ := by
    rw [Measure.map_map hh hg, hcomp, Measure.map_id]
  change pairDistanceVariance ν = pairDistanceVariance α ↔ _
  constructor
  · intro eq
    have eq' := he.mp eq
    let j (z : ℂ) := m + z
    let k (z : ℂ) := -m + z
    let t (z : ℂ) := r • m + z
    have hj : Measurable j := by unfold j; fun_prop
    have hk : Measurable k := by unfold k; fun_prop
    have ht : Measurable t := by unfold t; fun_prop
    have hcancel : j ∘ k = id := by funext z; simp [j, k, ← add_assoc]
    have hmove : h ∘ j = t ∘ h := by
      funext z
      change r • (m + z) = r • m + r • z
      exact smul_add r m z
    change μ.map k = ν.map g at eq'
    have hm : μ = (ν.map g).map j := by
      have q := congrArg (fun (ρ : Measure ℂ) => ρ.map j) eq'
      rwa [Measure.map_map hj hk, hcancel, Measure.map_id] at q
    have ha : α = ν.map t := by
      calc
        α = μ.map h := (hmap α).symm
        _ = ((ν.map g).map j).map h := congrArg (fun (ρ : Measure ℂ) => ρ.map h) hm
        _ = ((ν.map g).map h).map t := by
          rw [Measure.map_map hh hj, hmove, Measure.map_map ht hh]
        _ = ν.map t := by rw [hmap]
    have hb := planarUniformOn_closedBall_map_add_left (r • m) r
    change ν.map t = _ at hb
    rw [hb] at ha
    exact ⟨r • m, (planarUniformOn_ae_eq hS isClosed_closedBall.measurableSet
      (hvol _).symm hS0 hST).mp ha⟩
  · rintro ⟨a, ha⟩
    have hm := (planarUniformOn_ae_eq hS isClosed_closedBall.measurableSet
      (hvol a).symm hS0 hST).mpr ha
    have hb := planarUniformOn_closedBall_map_add_left a r
    rw [← hb] at hm
    rw [show α = ν.map (fun z : ℂ => a + z) from hm, pairDistanceVariance_map_add_left]

end VarianceCut
#print axioms VarianceCut.planar_finite_area_set_disk_variance_eq_iff

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal
namespace VarianceCut

theorem evariance_eq_extendedPairDistanceVariance (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    evariance (fun p : ℂ × ℂ => ‖p.1-p.2‖) (μ.prod μ) = extendedPairDistanceVariance μ := by
  classical
  have hM : AEStronglyMeasurable (fun p : ℂ × ℂ => ‖p.1-p.2‖) (μ.prod μ) := by fun_prop
  have hI := memLp_two_iff_integrable_sq hM
  unfold extendedPairDistanceVariance
  split_ifs with h
  · have hp := hI.mpr h
    rw [← hp.ofReal_variance_eq, variance_eq_sub hp]
    rfl
  · exact evariance_eq_top hM (fun q => h (hI.mp q))

theorem pairDistanceVariance_nonneg_planar (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (h : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2) (μ.prod μ)) :
    0 ≤ pairDistanceVariance μ := by
  have hM : AEStronglyMeasurable (fun p : ℂ × ℂ => ‖p.1-p.2‖) (μ.prod μ) := by fun_prop
  have hEq := variance_eq_sub ((memLp_two_iff_integrable_sq hM).mpr h)
  rw [← show variance (fun p : ℂ × ℂ => ‖p.1-p.2‖) (μ.prod μ) = pairDistanceVariance μ from hEq]
  exact variance_nonneg _ _

theorem planar_finite_area_set_disk_extended_variance_eq_iff (S : Set ℂ) (hS : MeasurableSet S)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞) :
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    extendedPairDistanceVariance (planarUniformOn (closedBall 0 r)) =
      extendedPairDistanceVariance (planarUniformOn S) ↔
    ∃ a : ℂ, S =ᵐ[(volume : Measure ℂ)] closedBall a r := by
  classical
  let v := (volume : Measure ℂ) S
  let r := Real.sqrt (v.toReal / Real.pi)
  have hq : 0 < v.toReal / Real.pi := div_pos (ENNReal.toReal_pos hS0 hST) Real.pi_pos
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hrv : Real.pi*r^2 = v.toReal := by
    unfold r
    rw [Real.sq_sqrt hq.le]
    field_simp [Real.pi_ne_zero]
  have hVr : ENNReal.ofReal (Real.pi*r^2) = v := by
    rw [hrv, ENNReal.ofReal_toReal hST]
  have hvol (a : ℂ) : (volume : Measure ℂ) (closedBall a r) = v := by
    rw [Measure.addHaar_closedBall' volume a hr.le, Complex.finrank_real_complex,
      planar_closed_unit_disk_volume, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm, hVr]
  have prob (a : ℂ) : IsProbabilityMeasure (planarUniformOn (closedBall a r)) :=
    planarUniformOn_probability _ (by rw [hvol]; exact hS0) (by rw [hvol]; exact hST)
  have hpairB (a : ℂ) : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2)
      ((planarUniformOn (closedBall a r)).prod (planarUniformOn (closedBall a r))) := by
    let _ := prob a
    apply pair_second_moment_of_coordinate_second
    have hc : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall a r)).smul_measure
      (ENNReal.inv_ne_top.mpr (by rw [hvol]; exact hS0))
  let _ := prob 0
  let _ := planarUniformOn_probability S hS0 hST
  change extendedPairDistanceVariance (planarUniformOn (closedBall 0 r)) =
      extendedPairDistanceVariance (planarUniformOn S) ↔ _
  by_cases hpair : Integrable (fun p : ℂ × ℂ => ‖p.1-p.2‖^2)
      ((planarUniformOn S).prod (planarUniformOn S))
  · simp only [extendedPairDistanceVariance, if_pos (hpairB 0), if_pos hpair]
    rw [ENNReal.ofReal_eq_ofReal_iff (pairDistanceVariance_nonneg_planar _ (hpairB 0))
        (pairDistanceVariance_nonneg_planar _ hpair)]
    exact planar_finite_area_set_disk_variance_eq_iff S hS hS0 hST hpair
  · constructor
    · simp [extendedPairDistanceVariance, hpairB 0, hpair]
    · rintro ⟨a, ha⟩
      have hb := (planarUniformOn_ae_eq hS isClosed_closedBall.measurableSet
        (hvol a).symm hS0 hST).mpr ha
      exact False.elim (hpair (by rw [hb]; exact hpairB a))

end VarianceCut
#print axioms VarianceCut.evariance_eq_extendedPairDistanceVariance
#print axioms VarianceCut.planar_finite_area_set_disk_extended_variance_eq_iff


end NativeLow
