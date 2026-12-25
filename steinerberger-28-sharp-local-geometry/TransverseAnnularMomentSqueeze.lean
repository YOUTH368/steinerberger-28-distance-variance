/- SPDX-License-Identifier: MIT -/
import RadialAnnulusHaarPowerMoment
import CalibratedNegativeDimension
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact nonnegative radial power moment squeeze on the genuine moving
transverse sets, by direct annular inclusions. Any natural power is permitted. -/
theorem transverse_haar_power_moment_tendsto_of_rescaled_negative_annular_sandwich
    {ι:Type*} {l:Filter ι} (e:ι→E) (he:∀ i,‖e i‖=1)
    (hd:2≤Module.finrank ℝ E)
    (H:ι→ℝ) (hH:Tendsto H l (𝓝 0))
    (S:∀ i, Set (ℝ∙e i)ᗮ) (k:ℕ)
    {τ:ℝ} (hτ:0<τ)
    (hτhi:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)))
    (hSand:∀ η:ℝ, 0<η → 0<τ-η →
      τ+η<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)) →
      ∀ᶠ i in l,
        radialAnnulus (calibratedNegativeInnerRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) (τ+η)/(1-τ*H i))
          (calibratedNegativeOuterRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) (τ+η)/(1-τ*H i)) ⊆ S i ∧
        S i ⊆ radialAnnulus (calibratedNegativeInnerRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) (τ-η)/(1-τ*H i))
          (calibratedNegativeOuterRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) (τ-η)/(1-τ*H i))) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    let m := Module.finrank ℝ E-1
    Tendsto (fun i=>(∫ x:(ℝ∙e i)ᗮ in S i,‖x‖^k)/
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l
      (𝓝 (((m:ℝ)/((m:ℝ)+k))*(calibratedNegativeOuterRadius T τ ^ (m+k)-calibratedNegativeInnerRadius T τ ^ (m+k)))) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let m := Module.finrank ℝ E-1
  let M := m+k
  let C := (m:ℝ)/((m:ℝ)+k)
  let D := 1/(d*(d+2))
  let a := calibratedNegativeInnerRadius T
  let b := calibratedNegativeOuterRadius T
  let A := fun u:ℝ=>C*(b u^M-a u^M)
  let s := fun i=>1-τ*H i
  let V := fun i=>(∫ x:(ℝ∙e i)ᗮ in S i,‖x‖^k)/
    (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)
  change Tendsto V l (𝓝 (A τ))
  have hd0 : 0<d := by
    unfold d
    exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hτD : τ<D := hτhi
  have hAcont : Continuous A :=
    continuous_const.mul (((continuous_negative_outer_radius T).pow M).sub ((continuous_negative_inner_radius T).pow M))
  have hs : Tendsto s l (𝓝 (1:ℝ)) := by unfold s; simpa using (hH.const_mul τ).const_sub 1
  have hspos := hs.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hPow (c:ℝ) : Tendsto (fun i=>(c/s i)^M) l (𝓝 (c^M)) := by
    have hc : Tendsto (fun _:ι=>c) l (𝓝 c) := tendsto_const_nhds
    simpa only [Pi.div_apply,div_one] using (hc.div hs one_ne_zero).pow M
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hLocal⟩ := Metric.continuousAt_iff.mp (hAcont.continuousAt (x:=τ)) (ε/3) (by positivity)
  let η := min (δ/2) (min (τ/2) ((D-τ)/2))
  have hη : 0<η := by
    unfold η
    exact lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hηδ : η<δ := (min_le_left _ _).trans_lt (by linarith)
  have hητ : η≤τ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηD : η≤(D-τ)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hτlo : 0<τ-η := by linarith
  have hτhi' : τ+η<D := by linarith
  have hAP : dist (A (τ+η)) (A τ)<ε/3 := hLocal (by
    rw [Real.dist_eq,show τ+η-τ=η by ring,abs_of_pos hη]
    exact hηδ)
  have hAM : dist (A (τ-η)) (A τ)<ε/3 := hLocal (by
    rw [Real.dist_eq,show τ-η-τ=-η by ring,abs_neg,abs_of_pos hη]
    exact hηδ)
  have hPlus := calibratedNegativeDimension_radius_spec hd0 (by linarith : 0<τ+η) hτhi'
  have hMinus := calibratedNegativeDimension_radius_spec hd0 hτlo (by linarith : τ-η<D)
  dsimp only at hPlus hMinus
  have hLlim : Tendsto (fun i=>C*((b (τ+η)/s i)^M-(a (τ+η)/s i)^M)) l (𝓝 (A (τ+η))) :=
    ((hPow (b (τ+η))).sub (hPow (a (τ+η)))).const_mul C
  have hUlim : Tendsto (fun i=>C*((b (τ-η)/s i)^M-(a (τ-η)/s i)^M)) l (𝓝 (A (τ-η))) :=
    ((hPow (b (τ-η))).sub (hPow (a (τ-η)))).const_mul C
  have hLEv := Metric.tendsto_nhds.1 hLlim (ε/3) (by positivity)
  have hUEv := Metric.tendsto_nhds.1 hUlim (ε/3) (by positivity)
  filter_upwards [hSand η hη hτlo hτhi',hspos,hLEv,hUEv] with i hi hsi hL hU
  let Ai : Set (ℝ∙e i)ᗮ := radialAnnulus (a (τ+η)/s i) (b (τ+η)/s i)
  let Ao : Set (ℝ∙e i)ᗮ := radialAnnulus (a (τ-η)/s i) (b (τ-η)/s i)
  have hin : Ai⊆S i := hi.1
  have hout : S i⊆Ao := hi.2
  let f : (ℝ∙e i)ᗮ→ℝ := fun x=>‖x‖^k
  have hAoB : Ao⊆closedBall (0:(ℝ∙e i)ᗮ) (b (τ-η)/s i) := by
    rw [show Ao=radialAnnulus (a (τ-η)/s i) (b (τ-η)/s i) from rfl,
      radialAnnulus_eq_closedBall_sdiff_ball]
    exact sdiff_subset
  have hiAo : IntegrableOn f Ao volume :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0:(ℝ∙e i)ᗮ) _) (by unfold f; fun_prop)).mono_set hAoB
  have hiS := hiAo.mono_set hout
  have hMloRaw := setIntegral_mono_set hiS
    (ae_of_all (volume.restrict (S i)) (fun x=>pow_nonneg (norm_nonneg x) _))
    (ae_of_all volume (fun _ hx=>hin hx))
  have hMhiRaw := setIntegral_mono_set hiAo
    (ae_of_all (volume.restrict Ao) (fun x=>pow_nonneg (norm_nonneg x) _))
    (ae_of_all volume (fun _ hx=>hout hx))
  have hVpos : 0<(volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hMlo := div_le_div_of_nonneg_right hMloRaw hVpos.le
  have hMhi := div_le_div_of_nonneg_right hMhiRaw hVpos.le
  have hai : 0≤a (τ+η)/s i := div_nonneg hPlus.1.le hsi.le
  have haibi : a (τ+η)/s i≤b (τ+η)/s i :=
    div_le_div_of_nonneg_right hPlus.2.1.le hsi.le
  have hao : 0≤a (τ-η)/s i := div_nonneg hMinus.1.le hsi.le
  have haobo : a (τ-η)/s i≤b (τ-η)/s i :=
    div_le_div_of_nonneg_right hMinus.2.1.le hsi.le
  change (∫ x:(ℝ∙e i)ᗮ in radialAnnulus (a (τ+η)/s i) (b (τ+η)/s i),‖x‖^k) /
    (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)≤V i at hMlo
  change V i≤(∫ x:(ℝ∙e i)ᗮ in radialAnnulus (a (τ-η)/s i) (b (τ-η)/s i),‖x‖^k) /
    (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1) at hMhi
  rw [transverse_radialAnnulus_normalized_haar_power_moment (e i) (he i) hd k hai haibi] at hMlo
  rw [transverse_radialAnnulus_normalized_haar_power_moment (e i) (he i) hd k hao haobo] at hMhi
  change C*((b (τ+η)/s i)^M-(a (τ+η)/s i)^M)≤V i at hMlo
  change V i≤C*((b (τ-η)/s i)^M-(a (τ-η)/s i)^M) at hMhi
  rw [Real.dist_eq] at hL hU hAP hAM ⊢
  refine abs_lt.2 ⟨?_,?_⟩
  · linarith only [hMlo,(abs_lt.mp hL).1,(abs_lt.mp hAP).1,hε]
  · linarith only [hMhi,(abs_lt.mp hU).2,(abs_lt.mp hAM).2,hε]

end OutwardTopGraph
#print axioms OutwardTopGraph.transverse_haar_power_moment_tendsto_of_rescaled_negative_annular_sandwich
