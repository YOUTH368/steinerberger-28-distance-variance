/- SPDX-License-Identifier: MIT -/
import InwardCapUniformDirection
import SharpApexMomentLocalization
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph InwardCapMoment ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A cut of fractional height τh misses the entire corresponding cap,
and the missing cap is contained in its unit-normal patch of radius 4√h. -/
theorem inward_cap_subset_local_patch
    (K:Set E) (g:E) (hg:‖g‖=1) {h τ:ℝ} (hh:0<h) (_hτ:0<τ) (hτ1:τ≤1)
    (hs:∀ x∈K,⟪g,x⟫_ℝ≤1-τ*h) :
    openInwardCap g (τ*h) ⊆ localAmbientPatch K g h := by
  intro x hx
  have hxB : x∈closedBall (0:E) 1 := hx.1
  have hxI : 1-τ*h<⟪g,x⟫_ℝ := hx.2
  have hxK : x∉K := fun hk => not_lt_of_ge (hs x hk) hxI
  have hxN : ‖x‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hxB
  have hτh : τ*h≤h := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ1 hh.le
  have hsq := norm_sub_sq_real g x
  rw [hg] at hsq
  have hxSq : ‖x‖^2≤1 := by nlinarith [norm_nonneg x]
  have hsq' : ‖g-x‖^2≤16*h := by linarith
  have hRadSq : (4*Real.sqrt h)^2=16*h := by rw [mul_pow,Real.sq_sqrt hh.le]; norm_num
  have hRad : ‖g-x‖≤4*Real.sqrt h :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [hRadSq]; exact hsq')
  unfold localAmbientPatch
  refine ⟨Or.inr ⟨hxB,hxK⟩,?_⟩
  rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
  exact hRad

/-- Localized normalized weighted defect has at least the exact missing
cap moment of fractional height τh, not just the global moment. -/
theorem localized_inward_cap_moment_lower
    (K:Set E) (hc:IsCompact K) (g:E) (hg:‖g‖=1)
    {h τ:ℝ} (hh:0<h) (hτ:0<τ) (hτ1:τ≤1)
    (hs:∀ x∈K,⟪g,x⟫_ℝ≤1-τ*h) :
    capNormalizedDefect g (τ*h) / h^(((Module.finrank ℝ E:ℝ)+3)/2)
      ≤ localAmbientPatchMoment K g h := by
  let B := closedBall (0:E) 1
  let U := localAmbientPatch K g h
  let C := openInwardCap g (τ*h)
  let A := (volume:Measure E).real B
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  let φ : E→ℝ := fun x=>|‖x‖^2-1|
  have hA : 0<A := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hK := hc.isClosed.measurableSet
  have hU : MeasurableSet U := ((hK.diff hB).union (hB.diff hK)).inter isClosed_closedBall.measurableSet
  have hC : MeasurableSet C := hB.inter (measurableSet_lt measurable_const (by fun_prop))
  have hbU : Bornology.IsBounded U := isBounded_closedBall.subset inter_subset_right
  have hUfin : (volume:Measure E) U≠∞ := hbU.measure_lt_top.ne
  obtain ⟨R,hR⟩ := hbU.subset_closedBall (0:E)
  have hIntSq : IntegrableOn (fun x:E=>‖x‖^2) U volume := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall U hU 0 R hR hUfin
  have hInt : IntegrableOn φ U volume := (hIntSq.sub (integrableOn_const hUfin)).abs
  have hSub : C⊆U := inward_cap_subset_local_patch K g hg hh hτ hτ1 hs
  have hEq : (∫ x:E in C,(1-‖x‖^2))=∫ x:E in C,φ x := by
    apply setIntegral_congr_fun hC
    intro x hx
    have hxN : ‖x‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hx.1
    unfold φ
    rw [abs_of_nonpos (by nlinarith [norm_nonneg x] : ‖x‖^2-1≤0)]
    ring
  have hMono := setIntegral_mono_set hInt
    (ae_of_all (volume.restrict U) (fun x=>abs_nonneg (‖x‖^2-1)))
    (ae_of_all volume (fun _ hx=>hSub hx))
  unfold capNormalizedDefect
  change ((∫ x:E in C,1-‖x‖^2)/A)/P≤(∫ x:E in U,φ x)/(A*P)
  rw [hEq,div_div]
  exact div_le_div_of_nonneg_right hMono (mul_nonneg hA.le hP.le)

/-- Positive cap coefficient, independent of the profile direction once
the direction is a unit vector. -/
theorem inward_cap_coefficient_pos (e:E) : 0<capCoefficient e := by
  unfold capCoefficient
  dsimp only
  have hA : 0<(volume:Measure E).real (closedBall (0:E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hW : 0<(volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:(ℝ∙e)ᗮ) zero_lt_one).ne' measure_closedBall_lt_top.ne
  positivity

end SharpMomentGeometry
#print axioms SharpMomentGeometry.inward_cap_subset_local_patch
#print axioms SharpMomentGeometry.localized_inward_cap_moment_lower
#print axioms SharpMomentGeometry.inward_cap_coefficient_pos
