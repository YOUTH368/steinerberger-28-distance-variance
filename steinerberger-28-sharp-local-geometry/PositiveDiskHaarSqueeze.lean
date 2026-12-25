/- SPDX-License-Identifier: MIT -/
import RadialAnnulusHaarVolume
import AnnularSymmDiffBudget
import CalibratedRadialLevel
import CalibratedNegativeDimension
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem transverse_closedBall_normalized_haar_volume
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {r:ℝ} (hr:0≤r) :
    (volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 r) /
      (volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1) =
      r^(Module.finrank ℝ E-1) := by
  have hA : radialAnnulus (0:ℝ) r = closedBall (0:(ℝ∙e)ᗮ) r := by
    rw [radialAnnulus_eq_closedBall_sdiff_ball,ball_zero,sdiff_empty]
  have h := transverse_radialAnnulus_normalized_haar_volume e he hd (a:=0) (b:=r) le_rfl hr
  rw [hA,zero_pow (by omega : Module.finrank ℝ E-1≠0),sub_zero] at h
  exact h

/-- A simultaneous volume and absolute symmetric-difference squeeze,
valid for moving transverse spaces, with no measurability required of S.
The normalization is by the unit transverse Haar ball in each space. -/
theorem normalized_positive_disk_volume_and_symmDiff_tendsto
    {ι:Type*} {l:Filter ι} (e:ι→E) (he:∀ i,‖e i‖=1)
    (hd:2≤Module.finrank ℝ E)
    (H:ι→ℝ) (hH:Tendsto H l (𝓝 0)) (S:∀ i, Set (ℝ∙e i)ᗮ)
    {τ:ℝ} (hτ:0<τ) (hτ1:τ<1)
    (hSand:∀ η:ℝ,0<η→0<τ-η→τ+η<1→
      let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
      ∀ᶠ i in l, let s:=1+τ*H i
        closedBall 0 (calibratedRadialLevelRadius T (τ+η)/s)⊆S i ∧
        S i⊆closedBall 0 (calibratedRadialLevelRadius T (τ-η)/s)) :
    let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
    let a:=calibratedRadialLevelRadius T τ
    let m:=Module.finrank ℝ E-1
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i)/
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 (a^m)) ∧
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i ∆ closedBall 0 a)/
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let m := Module.finrank ℝ E-1
  let a := calibratedRadialLevelRadius T
  let s := fun i=>1+τ*H i
  let V := fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)
  let F := fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i)/V i
  let G := fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i ∆ closedBall 0 (a τ))/V i
  change Tendsto F l (𝓝 (a τ^m)) ∧ Tendsto G l (𝓝 0)
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by
    unfold T calibratedRadius
    positivity
  have hAcont : Continuous a := by unfold a calibratedRadialLevelRadius; fun_prop
  have hApos : 0<a τ := (calibrated_radial_level_radius_spec hT hτ hτ1).1
  have hs : Tendsto s l (𝓝 (1:ℝ)) := by unfold s; simpa using tendsto_const_nhds.add (hH.const_mul τ)
  have hspos := hs.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hlim (c:ℝ) : Tendsto (fun i=>c/s i) l (𝓝 c) := by
    have hc : Tendsto (fun _:ι=>c) l (𝓝 c) := tendsto_const_nhds
    have hx := hc.div hs one_ne_zero
    rw [div_one] at hx
    convert hx using 1
    funext i
    rfl
  let g := fun η:ℝ=> (max (a (τ-η)) (a τ))^m-(min (a (τ+η)) (a τ))^m
  have hg0 : g 0=0 := by simp [g]
  have hgcont : Continuous g :=
    ((((hAcont.comp (continuous_const.sub continuous_id)).max continuous_const).pow m).sub
      (((hAcont.comp (continuous_const.add continuous_id)).min continuous_const).pow m))
  have hBoth : ∀ ε:ℝ,0<ε→∀ᶠ i in l, dist (F i) (a τ^m)<ε ∧ dist (G i) 0<ε := by
    intro ε hε
    obtain ⟨δ,hδ,hLocal⟩ := Metric.continuousAt_iff.mp (hgcont.continuousAt (x:=0)) (ε/2) (by positivity)
    let η := min (δ/2) (min (τ/2) ((1-τ)/2))
    have hη : 0<η := by unfold η; exact lt_min (by positivity) (lt_min (by positivity) (by linarith))
    have hηδ : η≤δ/2 := min_le_left _ _
    have hητ : η≤τ/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη1 : η≤(1-τ)/2 := (min_le_right _ _).trans (min_le_right _ _)
    have hτlo : 0<τ-η := by linarith
    have hτhi : τ+η<1 := by linarith
    have hgη := hLocal (show dist η 0<δ by rw [Real.dist_eq,sub_zero,abs_of_pos hη]; linarith)
    rw [hg0,Real.dist_eq,sub_zero] at hgη
    have hgη' : g η<ε := (le_abs_self _).trans_lt (hgη.trans (by linarith))
    have hp := (calibrated_radial_level_radius_spec hT (show 0<τ+η by positivity) hτhi).1
    have hm := (calibrated_radial_level_radius_spec hT hτlo (show τ-η<1 by linarith)).1
    let Rlo := fun i=>min (a (τ+η)/s i) (a τ)
    let Rhi := fun i=>max (a (τ-η)/s i) (a τ)
    have hlimGap : Tendsto (fun i=>Rhi i^m-Rlo i^m) l (𝓝 (g η)) := by
      exact (((hlim (a (τ-η))).max tendsto_const_nhds).pow m).sub
        (((hlim (a (τ+η))).min tendsto_const_nhds).pow m)
    have hGapEv := hlimGap.eventually (Iio_mem_nhds hgη')
    filter_upwards [hSand η hη hτlo hτhi,hspos,hGapEv] with i hi hsi hGap
    change closedBall (0:(ℝ∙e i)ᗮ) (a (τ+η)/s i)⊆S i ∧
      S i⊆closedBall (0:(ℝ∙e i)ᗮ) (a (τ-η)/s i) at hi
    change 0<s i at hsi
    change Rhi i^m-Rlo i^m<ε at hGap
    let I : Set (ℝ∙e i)ᗮ := closedBall 0 (Rlo i)
    let O : Set (ℝ∙e i)ᗮ := closedBall 0 (Rhi i)
    let A : Set (ℝ∙e i)ᗮ := closedBall 0 (a τ)
    have hIS : I⊆S i := (closedBall_subset_closedBall (min_le_left _ _)).trans hi.1
    have hSO : S i⊆O := hi.2.trans (closedBall_subset_closedBall (le_max_left _ _))
    have hIA : I⊆A := closedBall_subset_closedBall (min_le_right _ _)
    have hAO : A⊆O := closedBall_subset_closedBall (le_max_right _ _)
    have hOf : (volume:Measure (ℝ∙e i)ᗮ) O≠∞ := measure_closedBall_lt_top.ne
    have hV : 0<V i := ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
    have hIm : MeasurableSet I := measurableSet_closedBall
    have hLo0 : 0≤Rlo i := le_min (div_nonneg hp.le hsi.le) hApos.le
    have hHi0 : 0≤Rhi i := hApos.le.trans (le_max_right _ _)
    have hIV : (volume:Measure (ℝ∙e i)ᗮ).real I/V i=Rlo i^m :=
      transverse_closedBall_normalized_haar_volume (e i) (he i) hd hLo0
    have hOV : (volume:Measure (ℝ∙e i)ᗮ).real O/V i=Rhi i^m :=
      transverse_closedBall_normalized_haar_volume (e i) (he i) hd hHi0
    have hAV : (volume:Measure (ℝ∙e i)ᗮ).real A/V i=a τ^m :=
      transverse_closedBall_normalized_haar_volume (e i) (he i) hd hApos.le
    have hBudget := normalized_symmDiff_le_common_sandwich (μ:=volume) hV hIS hIA hSO hAO hIm hOf
    rw [hOV,hIV] at hBudget
    have hSF := measure_ne_top_of_subset hSO hOf
    have hAF := measure_ne_top_of_subset hAO hOf
    have hFl := div_le_div_of_nonneg_right (measureReal_mono hIS hSF) hV.le
    have hFh := div_le_div_of_nonneg_right (measureReal_mono hSO hOf) hV.le
    have hAl := div_le_div_of_nonneg_right (measureReal_mono hIA hAF) hV.le
    have hAh := div_le_div_of_nonneg_right (measureReal_mono hAO hOf) hV.le
    rw [hIV] at hFl hAl
    rw [hOV] at hFh hAh
    rw [hAV] at hAl hAh
    change Rlo i^m≤F i at hFl
    change F i≤Rhi i^m at hFh
    constructor
    · rw [Real.dist_eq]
      exact abs_lt.2 ⟨by linarith only [hFl,hAh,hGap],by linarith only [hFh,hAl,hGap]⟩
    · rw [Real.dist_eq,sub_zero]
      have hG0 : 0≤G i := div_nonneg measureReal_nonneg hV.le
      rw [abs_of_nonneg hG0]
      exact hBudget.trans_lt hGap
  constructor
  · apply Metric.tendsto_nhds.2
    intro ε hε
    exact (hBoth ε hε).mono (fun _ hi=>hi.1)
  · apply Metric.tendsto_nhds.2
    intro ε hε
    exact (hBoth ε hε).mono (fun _ hi=>hi.2)

end OutwardTopGraph
#print axioms OutwardTopGraph.transverse_closedBall_normalized_haar_volume
#print axioms OutwardTopGraph.normalized_positive_disk_volume_and_symmDiff_tendsto
