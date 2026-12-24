/- SPDX-License-Identifier: MIT -/
import SharpRadialLevelAngularLower
import SymmetricActualRadialLevelShape
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The projection of every true positive height radial superlevel covers the calibrated inner disk up to the explicit radial normalization error. -/
theorem symmetric_radial_level_projected_inner_approximation
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ η:ℝ} (hτ:0<τ) (hη:0<η) (hτhi:τ+2*η<1) :
    ∀ᶠ i in l, ∀ x:(ℝ∙e i)ᗮ,
      ‖x‖≤calibratedRadialLevelRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) (τ+2*η) →
      ∃ f:E, ‖f‖=1 ∧ ∃ r:ℝ, 1+τ*unitHausdorff (K i)≤r ∧
        r•f∈closure (K i) ∧ 0≤⟪f,e i⟫_ℝ ∧
        ‖(Real.sqrt (unitHausdorff (K i)))⁻¹ • (canonicalAxisCoordinates (e i) (he i) f).2 - x‖ ≤ 2*unitHausdorff (K i) := by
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
  have hProf := symmetric_asymptotic_optimal_actual_radial_superlevel_sandwich e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
    2 (by norm_num) (τ:=τ+η) (η:=η) hη (by linarith) (by linarith)
  have hSmall := hH.eventually (Iio_mem_nhds hη)
  have hTopMem := actual_axis_top_points_eventually_mem K hAdm hPos hH e he 2
  filter_upwards [hProf,hTopMem,hSmall,hAdm,hPos] with i hprof htopmem hsmall ha hp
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
  rcases hDir with ⟨hf,hrf,_hDist⟩
  let F := canonicalAxisCoordinates (e i) (he i)
  have hAX := (htopmem x hx2).2
  have hFp : F p=(top (axisProductBody C (e i) (he i)) (Real.sqrt (H i)•x),Real.sqrt (H i)•x) := by
    unfold p axisTopPoint
    exact F.apply_symm_apply _
  have hFf : F f=r⁻¹•F p := by unfold f; rw [map_smul]
  have hdot : 0≤⟪f,e i⟫_ℝ := by
    rw [←canonicalAxisCoordinates_fst (e i) (he i) f]
    change 0≤(F f).1
    rw [hFf,hFp]
    change 0≤r⁻¹*top (axisProductBody C (e i) (he i)) (Real.sqrt (H i)•x)
    exact mul_nonneg (inv_nonneg.mpr hr0.le) hAX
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
  refine ⟨f,hf,r,hrlo,?_,hdot,?_⟩
  · rwa [hrf]
  · have hsqrt : 0<Real.sqrt (H i) := Real.sqrt_pos.mpr hp
    have hsc : (Real.sqrt (H i))⁻¹ • (F f).2 = r⁻¹ • x := by
      rw [hFf,hFp]
      change (Real.sqrt (H i))⁻¹ • (r⁻¹ • (Real.sqrt (H i) • x)) = r⁻¹ • x
      rw [smul_smul,smul_smul]
      congr 1
      field_simp
    change ‖(Real.sqrt (H i))⁻¹ • (F f).2-x‖≤2*H i
    rw [hsc,←show (r⁻¹-1) • x = r⁻¹ • x - x by rw [sub_smul,one_smul], norm_smul,Real.norm_eq_abs]
    have hr1 : 1≤r := by linarith [mul_nonneg hτ.le hh0.le]
    have hri : r⁻¹≤1 := by exact inv_le_one_of_one_le₀ hr1
    have hi : 1-r⁻¹≤H i := by
      have hI : 1-r⁻¹=(r-1)/r := by field_simp
      rw [hI]
      apply (div_le_iff₀ hr0).2
      nlinarith only [hrhi, mul_nonneg hh0.le (sub_nonneg.mpr hr1)]
    rw [abs_of_nonpos (sub_nonpos.mpr hri)]
    calc
      _ = (1-r⁻¹)*‖x‖ := by ring
      _ ≤ H i*2 := mul_le_mul hi hx2 (norm_nonneg _) hh0.le
      _ = _ := by ring

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_radial_level_projected_inner_approximation
