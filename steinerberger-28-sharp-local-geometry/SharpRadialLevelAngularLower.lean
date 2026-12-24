/- SPDX-License-Identifier: MIT -/
import SharpActualRadialLevelShape
import OutwardAxisGeometry
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For an actual axial graph point p and its unit direction f, its
transverse coordinate gives a lower bound on angular chord distance. -/
theorem actual_top_direction_distance_lower
    (K:Set E) (e:E) (he:‖e‖=1) {h:ℝ} (hh:0<h) (x:(ℝ∙e)ᗮ)
    (hp:0<‖axisTopPoint K e he h x‖) :
    let p := axisTopPoint K e he h x
    let r := ‖p‖
    let f := r⁻¹•p
    ‖f‖=1 ∧ r•f=p ∧ ‖x‖/r≤‖e-f‖/Real.sqrt h := by
  dsimp only
  let p := axisTopPoint K e he h x
  let r := ‖p‖
  let f := r⁻¹•p
  have hr : 0<r := hp
  have hf : ‖f‖=1 := by
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
    change r⁻¹*r=1
    exact inv_mul_cancel₀ hr.ne'
  have hrf : r•f=p := by
    unfold f
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  let F := canonicalAxisCoordinates e he
  obtain ⟨_,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  have hFp : F p=(top (axisProductBody K e he) (Real.sqrt h•x),Real.sqrt h•x) := by
    unfold p axisTopPoint
    exact F.apply_symm_apply _
  have hFf : F f=r⁻¹•F p := by unfold f; rw [map_smul]
  have hn := hN (e-f)
  change (F (e-f)).1^2+‖(F (e-f)).2‖^2=‖e-f‖^2 at hn
  rw [map_sub,hFe,hFf,hFp] at hn
  change (1-r⁻¹*top (axisProductBody K e he) (Real.sqrt h•x))^2+
    ‖(0:(ℝ∙e)ᗮ)-r⁻¹•(Real.sqrt h•x)‖^2=‖e-f‖^2 at hn
  rw [zero_sub,norm_neg,smul_smul] at hn
  have hCoef : 0≤r⁻¹*Real.sqrt h := mul_nonneg (inv_nonneg.mpr hr.le) (Real.sqrt_nonneg _)
  have hNorm : ‖(r⁻¹*Real.sqrt h)•x‖=(r⁻¹*Real.sqrt h)*‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hCoef]
  rw [hNorm] at hn
  have hsq : ((r⁻¹*Real.sqrt h)*‖x‖)^2≤‖e-f‖^2 := by
    linarith only [hn,sq_nonneg (1-r⁻¹*top (axisProductBody K e he) (Real.sqrt h•x))]
  have hdist : (r⁻¹*Real.sqrt h)*‖x‖≤‖e-f‖ :=
    (sq_le_sq₀ (mul_nonneg hCoef (norm_nonneg _)) (norm_nonneg _)).1 hsq
  refine ⟨hf,hrf,?_⟩
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hh)).2
  have hEq : ‖x‖/r*Real.sqrt h=(r⁻¹*Real.sqrt h)*‖x‖ := by ring
  rwa [hEq]

end OutwardTopGraph
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every scaled transverse point in an explicit inner disk yields a
GENUINE radial direction reaching at least the prescribed positive height
fraction τ, and an explicit lower bound on its angular chord distance.
This works for every τ∈(0,1), not only τ≥1/2. -/
theorem asymptotic_optimal_radial_level_angular_lower
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ η:ℝ} (hτ:0<τ) (hη:0<η) (hτhi:τ+2*η<1) :
    ∀ᶠ i in l, ∀ x:(ℝ∙e i)ᗮ,
      ‖x‖≤calibratedRadialLevelRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) (τ+2*η) →
      ∃ f:E, ‖f‖=1 ∧ ∃ r:ℝ, 1+τ*unitHausdorff (K i)≤r ∧
        r•f∈closure (K i) ∧
        ‖x‖/(1+unitHausdorff (K i))≤‖e i-f‖/Real.sqrt (unitHausdorff (K i)) := by
  let H := fun i=>unitHausdorff (K i)
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  have hd0 : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : T^2=2*((Module.finrank ℝ E:ℝ)+2)/(Module.finrank ℝ E:ℝ) := Real.sq_sqrt (by positivity)
  have hd' : (2:ℝ)≤Module.finrank ℝ E := by exact_mod_cast hd
  have hTle : T≤2 := by
    have H' : T^2≤4 := by rw [hT2]; apply (div_le_iff₀ hd0).2; linarith
    nlinarith
  have hRad : calibratedRadialLevelRadius T (τ+2*η)<T :=
    (calibrated_radial_level_radius_spec hT (by positivity) hτhi).2.1
  have hProf := asymptotic_optimal_actual_radial_superlevel_sandwich e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
    2 (by norm_num) (τ:=τ+η) (η:=η) hη (by linarith) (by linarith)
  have hSmall := hH.eventually (Iio_mem_nhds hη)
  filter_upwards [hProf,hSmall,hAdm,hPos] with i hprof hsmall ha hp
  intro x hx
  have hx2 : ‖x‖≤2 := hx.trans (hRad.le.trans hTle)
  obtain ⟨hMem,hIn,_⟩ := hprof x hx2
  have hx' : ‖x‖≤calibratedRadialLevelRadius T (τ+η+η) := by
    rw [show τ+η+η=τ+2*η by ring]
    exact hx
  have hQ := hIn hx'
  let C := closure (K i)
  let p := axisTopPoint C (e i) (he i) (H i) x
  let r := ‖p‖
  let f := r⁻¹•p
  have hQ' : τ+η≤(r^2-1)/(2*H i) := hQ
  have hq := (le_div_iff₀ (show 0<2*H i by positivity)).1 hQ'
  have hτsq : τ^2≤1 := by nlinarith [sq_nonneg (1-τ)]
  have hs : H i<η := hsmall
  have hh0 : 0<H i := hp
  have hh1 : 0≤1+τ*H i := by positivity
  have hrlo : 1+τ*H i≤r := by
    apply (sq_le_sq₀ hh1 (norm_nonneg p)).1
    have hP : τ^2*(H i)^2≤(H i)^2 := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hτsq (sq_nonneg (H i))
    have hS := mul_le_mul_of_nonneg_left hs.le hh0.le
    nlinarith only [hq,hP,hS,mul_nonneg hη.le hh0.le]
  have hr0 : 0<r := by linarith [mul_nonneg hτ.le hh0.le]
  have hDir := actual_top_direction_distance_lower C (e i) (he i) hp x hr0
  change ‖f‖=1 ∧ r•f=p ∧ ‖x‖/r≤‖e i-f‖/Real.sqrt (H i) at hDir
  rcases hDir with ⟨hf,hrf,hDist⟩
  rcases ha with ⟨hcv,hV,hcenter⟩
  let B := closedBall (0:E) 1
  obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVC : (volume:Measure E) B=(volume:Measure E) C := hV.trans hVol.symm
  have hC0 : (volume:Measure E) C≠0 := hVC.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hCt : (volume:Measure E) C≠∞ := hVC.symm.trans_ne measure_closedBall_lt_top.ne
  have hbC := convex_isBounded_of_positive_finite_volume C isClosed_closure.measurableSet hcv.closure hC0 hCt
  have hcC : IsCompact C := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbC⟩
  have hneC : C.Nonempty := by
    by_contra hn
    exact hC0 (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have hHC : hausdorffDist C B=H i := rfl
  have hGeo := compact_convex_hausdorff_annulus_dichotomy C hcC hcv.closure hneC (hHC ▸ hp)
  dsimp only at hGeo
  rw [hHC] at hGeo
  have hrhi : r≤1+H i := by
    have H' := hGeo.2.1 hMem
    rw [mem_closedBall,dist_zero_right] at H'
    exact H'
  refine ⟨f,hf,r,hrlo,?_,?_⟩
  · rwa [hrf]
  · exact (div_le_div_of_nonneg_left (norm_nonneg x) hr0 hrhi).trans hDist

end SharpMomentGeometry
#print axioms OutwardTopGraph.actual_top_direction_distance_lower
#print axioms SharpMomentGeometry.asymptotic_optimal_radial_level_angular_lower
