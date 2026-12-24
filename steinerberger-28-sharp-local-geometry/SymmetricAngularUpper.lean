/- SPDX-License-Identifier: MIT -/
import SymmetricActualRadialLevelShape
import PositiveRadialLevelAxisBound
import OutwardNearApexCoordinates
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Global angular upper bound for ACTUAL outward directions attaining
a fixed fraction τ>0 of the maximal height, with the explicit limiting
superlevel radius and an arbitrarily small level and distance loss. -/
theorem symmetric_radial_level_projective_angular_upper
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ η ε:ℝ} (hτ:0<τ) (hη:0<η) (hτlo:0<τ-η) (hτhi:τ+η<1) (hε:0<ε) :
    ∀ᶠ i in l, ∀ f:E, ‖f‖=1 → ∀ r:ℝ, 1+τ*unitHausdorff (K i)≤r →
      r•f∈closure (K i) →
      min ‖e i-f‖ ‖(-e i)-f‖/Real.sqrt (unitHausdorff (K i)) <
        calibratedRadialLevelRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) (τ-η)+ε := by
  let H := fun i=>unitHausdorff (K i)
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  let a := calibratedRadialLevelRadius T (τ-η)
  have hd0 : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have ha : 0<a := (calibrated_radial_level_radius_spec hT hτlo (by linarith)).1
  have hProf := symmetric_asymptotic_optimal_actual_radial_superlevel_sandwich e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
    16 (by norm_num) hη hτlo hτhi
  have hSep := symmetric_asymptotic_optimal_positive_radial_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex τ hτ (by linarith)
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  have hSmallε := hH.eventually (Iio_mem_nhds (show 0<ε^2/1024 by positivity))
  filter_upwards [hProf,hSep,hSmall,hSmallε,hApex,hAdm,hPos,hSym] with i hprof hsep hs hsε _hap haAdm hp hsym
  intro g hg r hr hgK
  let f := if ‖e i-g‖≤‖(-e i)-g‖ then g else -g
  have hdistEq : ‖e i-f‖=min ‖e i-g‖ ‖(-e i)-g‖ := by
    unfold f
    split
    · rename_i hh
      rw [min_eq_left hh]
    · rename_i hh
      rw [min_eq_right (le_of_not_ge hh)]
      have H' : e i - -g = -((-e i)-g) := by abel
      rw [H',norm_neg]
  have hf : ‖f‖=1 := by
    unfold f
    split <;> simp [hg]
  have hfK : r•f∈closure (K i) := by
    unfold f
    split
    · exact hgK
    · rw [smul_neg]
      exact originSymmetric_closure (K i) hsym _ hgK
  rcases haAdm with ⟨hcv,hV,hcenter⟩
  let C := closure (K i)
  let B := closedBall (0:E) 1
  let h := H i
  obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVC : (volume:Measure E) B=(volume:Measure E) C := hV.trans hVol.symm
  have hC0 : (volume:Measure E) C≠0 := hVC.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hCt : (volume:Measure E) C≠∞ := hVC.symm.trans_ne measure_closedBall_lt_top.ne
  have hbC := convex_isBounded_of_positive_finite_volume C isClosed_closure.measurableSet hcv.closure hC0 hCt
  have hcC : IsCompact C := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbC⟩
  have hneC : C.Nonempty := by
    by_contra hn
    exact hC0 (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have hHC : hausdorffDist C B=h := rfl
  have hGeo := compact_convex_hausdorff_annulus_dichotomy C hcC hcv.closure hneC (hHC ▸ hp)
  dsimp only at hGeo
  rw [hHC] at hGeo
  have hr0 : 0<r := by linarith [mul_pos hτ hp]
  have hrhi : r≤1+h := by
    have H' := hGeo.2.1 hfK
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr0.le,hf,mul_one] at H'
    exact H'
  have hδhi := hsep g r hg hr hgK
  rw [←hdistEq] at hδhi
  let δ := ‖e i-f‖
  have hδ2 : δ^2≤64*h := by
    have H' := pow_le_pow_left₀ (norm_nonneg _) hδhi 2
    rw [mul_pow,Real.sq_sqrt hp.le] at H'
    nlinarith only [H']
  have hδ1 : δ^2≤1 := by linarith
  let debt := (1+h-r)/h
  have hh : 0<h := hp
  have hrEq : r=1+h*(1-debt) := by unfold debt; field_simp [hh.ne']; ring
  let F := canonicalAxisCoordinates (e i) (he i)
  let p := F (r•f)
  let y := (Real.sqrt h)⁻¹•p.2
  let u := ‖y‖
  obtain ⟨hz,hy,hE,hRepr⟩ := near_second_apex_scaled_coordinates (e i) f (he i) hf hp hr0.le hrEq
  change ‖y‖^2=r^2*(δ^2/h)*(1-δ^2/4) at hy
  change Real.sqrt h•y=p.2 at hRepr
  have hq0 : 0≤δ^2/h := by positivity
  have hqhi : δ^2/h≤64 := (div_le_iff₀ hp).2 (by linarith)
  have hfac0 : 0≤1-δ^2/4 := by linarith
  have hfac1 : 1-δ^2/4≤1 := by nlinarith
  have hr2 : r^2≤4 := by
    have H' : r≤2 := by linarith
    simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ hr0.le H' 2
  have hu16 : ‖y‖≤16 := by
    have H' : ‖y‖^2≤256 := by
      rw [hy]
      calc
        _≤4*(δ^2/h)*(1-δ^2/4) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr2 hq0) hfac0
        _≤4*64*(1-δ^2/4) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqhi (by norm_num)) hfac0
        _≤_ := by linarith
    nlinarith [norm_nonneg y]
  let Cₚ := axisProductBody C (e i) (he i)
  have hcP : IsCompact Cₚ := hcC.image F.toLinearMap.continuous_of_finiteDimensional
  have hpC : p∈Cₚ := ⟨r•f,hfK,rfl⟩
  obtain ⟨_,_,hN⟩ := canonicalAxisCoordinates_data (e i) (he i)
  have hpN : p.1^2+‖p.2‖^2=r^2 := by
    unfold p F
    rw [hN,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr0.le,hf,mul_one]
  have hp1 : 0≤p.1 := by
    have hi : ⟪f,e i⟫_ℝ=1-δ^2/2 := by
      have H' := norm_sub_sq_real (e i) f
      rw [he,hf,←real_inner_comm (e i) f] at H'
      change δ^2=(1:ℝ)^2-2*⟪f,e i⟫_ℝ+1^2 at H'
      linarith
    unfold p F
    rw [canonicalAxisCoordinates_fst,real_inner_smul_left,hi]
    exact mul_nonneg hr0.le (by linarith)
  have ht : p.1≤top Cₚ p.2 := le_top_of_mem Cₚ hcP hpC
  have htSq := pow_le_pow_left₀ hp1 ht 2
  have hpRad : τ≤(r^2-1)/(2*h) := by
    have hhτ : 0≤1+τ*h := by positivity
    have H' := pow_le_pow_left₀ hhτ hr 2
    apply (le_div_iff₀ (by positivity : 0<2*h)).2
    nlinarith only [H',sq_nonneg (τ*h)]
  have hTopRad : τ≤normalizedTopSquaredRadialExcess Cₚ h y := by
    unfold normalizedTopSquaredRadialExcess
    rw [hRepr]
    have hY : h*‖y‖^2=‖p.2‖^2 := by
      have hn : ‖Real.sqrt h•y‖=Real.sqrt h*‖y‖ := by
        have H' := norm_smul (Real.sqrt h) y
        simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg h)] using H'
      have hp2 : ‖p.2‖=‖Real.sqrt h•y‖ := congrArg (fun x:(ℝ∙e i)ᗮ=>‖x‖) hRepr.symm
      calc
        h*‖y‖^2=(Real.sqrt h*‖y‖)^2 := by rw [mul_pow,Real.sq_sqrt hh.le]
        _=‖p.2‖^2 := congrArg (fun t:ℝ=>t^2) (hp2.trans hn).symm
    rw [hY]
    apply hpRad.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [hpN,htSq]
  have hProfY := (hprof y hu16).2.2
  have hActual : τ≤(‖axisTopPoint C (e i) (he i) h y‖^2-1)/(2*h) := by
    rw [axis_top_point_radial_excess_eq _ _ _ hp y]
    exact hTopRad
  have hyA : ‖y‖≤a := hProfY hActual
  have hu2 := pow_le_pow_left₀ (norm_nonneg _) hyA 2
  have hr2lo : 1≤r^2 := by nlinarith [sq_nonneg (r-1),mul_nonneg hτ.le hp.le]
  have hLower : δ^2/h*(1-δ^2/4)≤‖y‖^2 := by
    rw [hy]
    have H' := mul_le_mul_of_nonneg_right hr2lo hq0
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H' hfac0
  have hErr1 : δ^2/4≤16*h := by linarith
  have hErr2 : (δ^2/h)*(δ^2/4)≤1024*h := by
    have H' := mul_le_mul hqhi hErr1 (by positivity : 0≤δ^2/4) (by norm_num : (0:ℝ)≤64)
    linarith
  have hBound : δ^2/h≤a^2+1024*h := by nlinarith only [hLower,hErr2,hu2]
  have hSmall : 1024*h<ε^2 := by linarith
  have hsqrt : 0<Real.sqrt h := Real.sqrt_pos.mpr hp
  have hqSq : (δ/Real.sqrt h)^2=δ^2/h := by rw [div_pow,Real.sq_sqrt hp.le]
  rw [←hdistEq]
  change δ/Real.sqrt h<a+ε
  apply (sq_lt_sq₀ (div_nonneg (norm_nonneg _) hsqrt.le) (by positivity)).1
  rw [hqSq]
  nlinarith [mul_pos ha hε]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_radial_level_projective_angular_upper
