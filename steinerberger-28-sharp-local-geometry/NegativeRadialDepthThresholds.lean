/- SPDX-License-Identifier: MIT -/
import NegativeProjectedAnnulus
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact dimensionless depth of the limiting inward radial defect. -/
def dimensionNegativeDepth (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ℝ :=
  1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))

omit [MeasurableSpace E] [BorelSpace E] in
theorem dimension_negative_depth_positive (hd:2≤Module.finrank ℝ E) :
    0<dimensionNegativeDepth E := by
  unfold dimensionNegativeDepth
  have H : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  positivity

omit [MeasurableSpace E] [BorelSpace E] in
theorem dimension_negative_depth_lt_one (hd:2≤Module.finrank ℝ E) :
    dimensionNegativeDepth E<1 := by
  unfold dimensionNegativeDepth
  have H : (2:ℝ)≤Module.finrank ℝ E := by exact_mod_cast hd
  exact (div_lt_one (by positivity)).2 (by nlinarith)

omit [MeasurableSpace E] [BorelSpace E] in
theorem calibrated_profile_global_depth_lower (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) (x:(ℝ∙e)ᗮ) :
    -dimensionNegativeDepth E≤calibratedRadialExcessProfile e x := by
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hSpec := calibrated_negative_depth_spec hT (calibratedRadius_sq_gt_two hd0)
  rw [calibrated_radial_excess_formula e he hd x]
  change -dimensionNegativeDepth E≤calibratedRadialValue T ‖x‖
  rw [show dimensionNegativeDepth E=calibratedNegativeDepth T by
    unfold dimensionNegativeDepth T; rw [calibratedNegativeDepth_dimension hd0]]
  exact hSpec.2.2 ‖x‖ (norm_nonneg _)

/-- A fixed radial deficiency larger than the exact limiting negative
depth is impossible on the selected hemisphere once the actual inward
directions are localized to the transverse disk and the true profile
converges uniformly. -/
theorem no_oriented_negative_radial_above_depth
    (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    {τ:ℝ} (hτD:dimensionNegativeDepth E<τ) (hτ1:τ≤1)
    (hBound:∀ᶠ i in l, ∀ y∈projectedNegativeRadialSet (closure (K i)) (e i) (he i)
      (unitHausdorff (K i)) τ, ‖y‖≤10)
    (hProfile:∀ δ:ℝ,0<δ→∀ᶠ i in l,∀ x:(ℝ∙e i)ᗮ, ‖x‖≤10 →
      |(‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x‖^2-1)/
        (2*unitHausdorff (K i))-calibratedRadialExcessProfile (e i) x|<δ) :
    ∀ᶠ i in l,∀ f:E,‖f‖=1→0≤⟪f,e i⟫_ℝ→
      (1-τ*unitHausdorff (K i))•f∈closure (K i) := by
  let H := fun i=>unitHausdorff (K i)
  let η := (τ-dimensionNegativeDepth E)/4
  have hη : 0<η := by unfold η; linarith
  have hτ : 0<τ := (dimension_negative_depth_positive hd).trans hτD
  have hSQ : Tendsto (fun i=>Real.sqrt (H i)) l (𝓝 0) := by
    simpa [Function.comp_def,H] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
  have hSR : Tendsto (fun i=>Real.sqrt (H i)*10) l (𝓝 0) := by simpa using hSQ.mul_const (10:ℝ)
  have hSmallX := hSR.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hSmallH := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hSm := hH.eventually (Iio_mem_nhds hη)
  have hPr := hProfile η hη
  filter_upwards [hAdm,hPos,hBound,hSmallX,hSmallH,hSm,hPr] with i ha hp hb hX hS hSm' hPr'
  intro f hf hdot
  by_contra! hm
  let C := closure (K i)
  let y := (Real.sqrt (H i))⁻¹•(canonicalAxisCoordinates (e i) (he i) f).2
  have hy : y∈projectedNegativeRadialSet C (e i) (he i) (H i) τ := ⟨f,hf,hdot,hm,rfl⟩
  have hy10 : ‖y‖≤10 := hb y hy
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hX' : Real.sqrt (H i)*10≤1-H i := by linarith
  obtain ⟨hx,hxy,hQ⟩ := missing_radial_direction_axis_top C hc hcv (e i) (he i) hp hS hτ hτ1 hi f hf hdot hm hX' hy10
  let x := (1-τ*H i)•y
  have hProf := abs_lt.mp (hPr' x hx)
  have hLow := calibrated_profile_global_depth_lower (e i) (he i) hd x
  have hτsq : τ^2≤1 := by nlinarith
  have hErr : τ^2*H i/2≤η := by
    have H' := mul_le_mul_of_nonneg_right hτsq hp.le
    change H i<η at hSm'
    linarith
  change (‖axisTopPoint C (e i) (he i) (H i) x‖^2-1)/(2*H i)< -τ+τ^2*H i/2 at hQ
  change (-(η) < (‖axisTopPoint C (e i) (he i) (H i) x‖^2-1)/(2*H i)-calibratedRadialExcessProfile (e i) x ∧ _) at hProf
  have hEq : τ-dimensionNegativeDepth E=4*η := by unfold η; ring
  linarith only [hQ,hProf.1,hLow,hErr,hEq,hη]

/-- At every fixed positive depth strictly below the limiting depth a
genuine missing direction exists eventually, as witnessed by an actual
top graph point on the annular trough. -/
theorem exists_negative_radial_below_depth
    (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    {τ:ℝ} (hτ:0<τ) (hτD:τ<dimensionNegativeDepth E)
    (hProfile:∀ δ:ℝ,0<δ→∀ᶠ i in l,∀ x:(ℝ∙e i)ᗮ, ‖x‖≤10 →
      |(‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x‖^2-1)/
        (2*unitHausdorff (K i))-calibratedRadialExcessProfile (e i) x|<δ) :
    ∀ᶠ i in l,∃ f:E,‖f‖=1 ∧ 0≤⟪f,e i⟫_ℝ ∧
      (1-τ*unitHausdorff (K i))•f∉closure (K i) := by
  let H := fun i=>unitHausdorff (K i)
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let η := (dimensionNegativeDepth E-τ)/2
  have hη : 0<η := by unfold η; linarith
  have hτ1 : τ≤1 := (hτD.trans (dimension_negative_depth_lt_one hd)).le
  have hηhi : τ+η<dimensionNegativeDepth E := by unfold η; linarith
  have hd' : (2:ℝ)≤d := by unfold d; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : T^2=2*(d+2)/d := calibratedRadius_sq_eq hd0
  have hTle : T≤2 := by
    have H' : T^2≤4 := by rw [hT2]; apply (div_le_iff₀ hd0).2; linarith
    nlinarith
  have hSpec := calibratedNegativeDimension_radius_spec hd0 (by positivity : 0<τ+η) hηhi
  change 0<calibratedNegativeInnerRadius T (τ+η) ∧ _ at hSpec
  have hSmallH := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hTopMem := actual_axis_top_points_eventually_mem K hAdm hPos hH e he 10
  have hPr := hProfile η hη
  filter_upwards [hAdm,hPos,hSmallH,hTopMem,hPr] with i ha hp hS ht hPr'
  let L := ℝ∙e i
  have he0 : e i≠0 := by intro h; have he_i:=he i; simp [h] at he_i
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hadd : Module.finrank ℝ Lᗮ+1=Module.finrank ℝ E := by
    have H' := L.finrank_add_finrank_orthogonal
    omega
  have hm : 0<Module.finrank ℝ Lᗮ := by omega
  let _ : Nontrivial Lᗮ := Module.nontrivial_of_finrank_pos hm
  obtain ⟨x,hx⟩ := exists_norm_eq (E:=Lᗮ) hSpec.1.le
  change ‖x‖=calibratedNegativeInnerRadius T (τ+η) at hx
  have hx10 : ‖x‖≤10 := by
    rw [hx]
    exact hSpec.2.1.le.trans (hSpec.2.2.1.le.trans (hTle.trans (by norm_num)))
  have hLev : calibratedRadialExcessProfile (e i) x≤-(τ+η) := by
    exact (calibrated_radial_profile_negative_level_iff (e i) (he i) hd (by positivity : 0<τ+η) hηhi x).2
      ⟨hx.ge,hx.le.trans hSpec.2.1.le⟩
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
  obtain ⟨hMem,hT0⟩ := ht x hx10
  have hP := abs_lt.mp (hPr' x hx10)
  have hQ : (‖axisTopPoint (closure (K i)) (e i) (he i) (H i) x‖^2-1)/(2*H i)≤-τ := by linarith
  obtain ⟨f,hf,hdot,hm,_⟩ := axis_top_missing_radial_direction (closure (K i)) hc hcv (e i) (he i) hp hS hτ hτ1 hi ho x hx10 hMem hT0 hQ
  exact ⟨f,hf,hdot,hm⟩

#print axioms dimension_negative_depth_positive
#print axioms dimension_negative_depth_lt_one
#print axioms calibrated_profile_global_depth_lower
#print axioms no_oriented_negative_radial_above_depth
#print axioms exists_negative_radial_below_depth
end SharpMomentGeometry
