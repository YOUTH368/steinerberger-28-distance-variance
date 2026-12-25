/- SPDX-License-Identifier: MIT -/
import NegativeAnnulusEndpointOrder
import AnnularSymmDiffBudget
import RadialAnnulusHaarVolume
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact positive-margin annular inclusions imply normalized Haar
symmetric-difference convergence in each genuine moving transverse space.
Unlike Hausdorff convergence, this controls the measure of all holes or
excesses combined. No measurability of the intermediate set is needed
for this outer-measure estimate. -/
theorem normalized_annular_symmDiff_tendsto_of_rescaled_sandwich
    (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (H:ι→ℝ) (hH:Tendsto H l (𝓝 0))
    (e:ι→E) (he:∀ i,‖e i‖=1) (S:(i:ι)→Set (ℝ∙e i)ᗮ)
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)))
    (hSand:∀ η:ℝ,0<η→0<τ-η→
      τ+η<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))→
      let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
      ∀ᶠ i in l, let s:=1-τ*H i
        radialAnnulus (calibratedNegativeInnerRadius T (τ+η)/s)
          (calibratedNegativeOuterRadius T (τ+η)/s) ⊆ S i ∧
        S i ⊆ radialAnnulus (calibratedNegativeInnerRadius T (τ-η)/s)
          (calibratedNegativeOuterRadius T (τ-η)/s)) :
    let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real
          (S i ∆ radialAnnulus (calibratedNegativeInnerRadius T τ) (calibratedNegativeOuterRadius T τ)) /
        (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0) := by
  dsimp only
  let d:ℝ := Module.finrank ℝ E
  let m:ℕ := Module.finrank ℝ E-1
  let T := calibratedRadius d
  let a := calibratedNegativeInnerRadius T
  let b := calibratedNegativeOuterRadius T
  let D := calibratedNegativeDepth T
  let s := fun i=>1-τ*H i
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hD : D=1/(d*(d+2)) := calibratedNegativeDepth_dimension hd0
  have hτD' : τ<D := by rw [hD]; exact hτD
  have hs : Tendsto s l (𝓝 1) := by unfold s; simpa using tendsto_const_nhds.sub (hH.const_mul τ)
  have hsPos := hs.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hlim (x:ℝ) : Tendsto (fun i=>x/s i) l (𝓝 x) := by
    have Hx := (tendsto_const_nhds (x:=x)).div hs one_ne_zero
    rw [div_one] at Hx
    convert Hx using 1
    funext i
    rfl
  let g := fun η:ℝ=> b (τ-η)^m-a (τ-η)^m-(b (τ+η)^m-a (τ+η)^m)
  have hg0 : g 0=0 := by simp [g]
  have hgcont : Continuous g := by
    unfold g a b calibratedNegativeOuterRadius calibratedNegativeInnerRadius
    fun_prop
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hδprop⟩ := Metric.continuousAt_iff.mp (hgcont.continuousAt (x:=0)) (ε/2) (by positivity)
  let η := min (δ/2) (min (τ/2) ((D-τ)/2))
  have hη : 0<η := by unfold η; exact lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hηδ : η≤δ/2 := min_le_left _ _
  have hητ : η≤τ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηD : η≤(D-τ)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hτlo : 0<τ-η := by linarith
  have hτhi : τ+η<D := by linarith
  have hηdist : dist η 0<δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hη]; linarith
  have hgη := hδprop hηdist
  rw [hg0,Real.dist_eq,sub_zero] at hgη
  have hgη' : g η<ε/2 := (le_abs_self _).trans_lt hgη
  have hlo := calibratedNegativeDimension_radius_spec hd0 hτlo (show τ-η<1/(d*(d+2)) by rw [←hD]; linarith)
  have hhi := calibratedNegativeDimension_radius_spec hd0 (by positivity : 0<τ+η) (show τ+η<1/(d*(d+2)) by rwa [←hD])
  change 0<a (τ-η) ∧ a (τ-η)<b (τ-η) ∧ _ at hlo
  change 0<a (τ+η) ∧ a (τ+η)<b (τ+η) ∧ _ at hhi
  have hNest := eventual_rescaled_negative_endpoints_nested H hH hη hτhi
  have hInc := hSand η hη hτlo (by change τ+η<1/(d*(d+2)); rw [←hD]; exact hτhi)
  have hLim : Tendsto (fun i=>(b (τ-η)/s i)^m-(a (τ-η)/s i)^m-
      ((b (τ+η)/s i)^m-(a (τ+η)/s i)^m)) l (𝓝 (g η)) := by
    have H₁ := ((hlim (b (τ-η))).pow m).sub ((hlim (a (τ-η))).pow m)
    have H₂ := ((hlim (b (τ+η))).pow m).sub ((hlim (a (τ+η))).pow m)
    exact H₁.sub H₂
  have hEventually := hLim.eventually (Iio_mem_nhds (show g η<ε by linarith))
  filter_upwards [hsPos,hNest,hInc,hEventually] with i hp hn hi hE
  let V := (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)
  let I : Set (ℝ∙e i)ᗮ := radialAnnulus (a (τ+η)/s i) (b (τ+η)/s i)
  let O : Set (ℝ∙e i)ᗮ := radialAnnulus (a (τ-η)/s i) (b (τ-η)/s i)
  let A : Set (ℝ∙e i)ᗮ := radialAnnulus (a τ) (b τ)
  change 0<s i at hp
  change a (τ-η)/s i≤a τ ∧ a τ≤a (τ+η)/s i ∧
    b (τ+η)/s i≤b τ ∧ b τ≤b (τ-η)/s i at hn
  change I⊆S i ∧ S i⊆O at hi
  have hIA : I⊆A := radial_annulus_subset_of_endpoints hn.2.1 hn.2.2.1
  have hAO : A⊆O := radial_annulus_subset_of_endpoints hn.1 hn.2.2.2
  have hIm : MeasurableSet I := by
    unfold I
    rw [radialAnnulus_eq_closedBall_sdiff_ball]
    exact measurableSet_closedBall.diff measurableSet_ball
  have hOf : (volume:Measure (ℝ∙e i)ᗮ) O≠∞ := by
    unfold O
    rw [radialAnnulus_eq_closedBall_sdiff_ball]
    exact measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  have hV : 0<V := ENNReal.toReal_pos (measure_closedBall_pos volume (0:(ℝ∙e i)ᗮ) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hBudget := normalized_symmDiff_le_common_sandwich (μ:=volume) hV hi.1 hIA hi.2 hAO hIm hOf
  change (volume:Measure (ℝ∙e i)ᗮ).real (S i ∆ A)/V≤
    (volume:Measure (ℝ∙e i)ᗮ).real O/V-(volume:Measure (ℝ∙e i)ᗮ).real I/V at hBudget
  have hOvol : (volume:Measure (ℝ∙e i)ᗮ).real O/V=
      (b (τ-η)/s i)^m-(a (τ-η)/s i)^m :=
    transverse_radialAnnulus_normalized_haar_volume (e i) (he i) hd (div_nonneg hlo.1.le hp.le)
      (div_le_div_of_nonneg_right hlo.2.1.le hp.le)
  have hIvol : (volume:Measure (ℝ∙e i)ᗮ).real I/V=
      (b (τ+η)/s i)^m-(a (τ+η)/s i)^m :=
    transverse_radialAnnulus_normalized_haar_volume (e i) (he i) hd (div_nonneg hhi.1.le hp.le)
      (div_le_div_of_nonneg_right hhi.2.1.le hp.le)
  rw [hOvol,hIvol] at hBudget
  rw [Real.dist_eq,sub_zero]
  change |(volume:Measure (ℝ∙e i)ᗮ).real (S i ∆ A)/V|<ε
  rw [abs_of_nonneg (div_nonneg measureReal_nonneg hV.le)]
  exact hBudget.trans_lt hE

end OutwardTopGraph
#print axioms OutwardTopGraph.normalized_annular_symmDiff_tendsto_of_rescaled_sandwich
