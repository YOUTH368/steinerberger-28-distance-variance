/- SPDX-License-Identifier: MIT -/
import SharpNormalizationHausdorffLimit
import SharpNormalizationLimit
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Conditional native coefficient transfer to equal-volume centered bodies,
relative to the normalized body's own actual Hausdorff radius. This formally
preserves an already established local radial-moment coefficient but does not
construct an asymptotically sharp family. -/
theorem actual_haar_witness_normalization_preserves_coefficient
    (hd : 2 ≤ Module.finrank ℝ E)
    {ι : Type*} {l : Filter ι} (K : ι→Set E)
    {A C R D : ℝ} (hA : 2<A) (hC : 0≤C) (hR₀ : 0≤R) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let h (i : ι) := hausdorffDist (K i) B
    let v (i : ι) := (volume : Measure E).real (K i)/V-1
    let a (i : ι) := ∫ x : E, x ∂normalizedVolume (K i)
    let g (i : ι) := V⁻¹*((∫ x : E in K i, ‖x‖^2-1)-(∫ x : E in B, ‖x‖^2-1))
    let r (i : ι) := (1+v i)^(1/d)
    let L (i : ι) := (fun x : E => a i+r i • x) ⁻¹' (K i)
    let H (i : ι) := hausdorffDist (L i) B
    let G (i : ι) := (∫ x : E, ‖x‖^2 ∂normalizedVolume (L i))-
      (∫ x : E, ‖x‖^2 ∂normalizedVolume B)
    Tendsto h l (𝓝 0) →
    (∀ᶠ i in l, IsClosed (K i) ∧ Convex ℝ (K i) ∧ Bornology.IsBounded (K i) ∧
      (volume : Measure E) (K i) ≠ 0 ∧ (∀ x∈K i, ‖x‖≤R) ∧
      0<h i ∧ |v i|≤1/2 ∧ |v i|≤ C*(h i)^(A-1) ∧
      ‖a i‖≤ C*(h i)^(A-1) ∧ |g i|≤ C*(h i)^A) →
    Tendsto (fun i => g i/(h i)^A) l (𝓝 D) →
    (∀ᶠ i in l, IsClosed (L i) ∧ Convex ℝ (L i) ∧ Bornology.IsBounded (L i) ∧
      (volume : Measure E) (L i) = (volume : Measure E) B ∧
      (∫ x : E, x ∂normalizedVolume (L i)) = 0) ∧
    Tendsto (fun i => H i/h i) l (𝓝 1) ∧
    Tendsto (fun i => G i/(H i)^A) l (𝓝 D) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let h (i : ι) := hausdorffDist (K i) B
  let v (i : ι) := (volume : Measure E).real (K i)/V-1
  let a (i : ι) := ∫ x : E, x ∂normalizedVolume (K i)
  let g (i : ι) := V⁻¹*((∫ x : E in K i, ‖x‖^2-1)-(∫ x : E in B, ‖x‖^2-1))
  let r (i : ι) := (1+v i)^(1/d)
  let L (i : ι) := (fun x : E => a i+r i • x) ⁻¹' (K i)
  let H (i : ι) := hausdorffDist (L i) B
  let G (i : ι) := (∫ x : E, ‖x‖^2 ∂normalizedVolume (L i))-
    (∫ x : E, ‖x‖^2 ∂normalizedVolume B)
  change Tendsto h l (𝓝 0) →
    (∀ᶠ i in l, IsClosed (K i) ∧ Convex ℝ (K i) ∧ Bornology.IsBounded (K i) ∧
      (volume : Measure E) (K i) ≠ 0 ∧ (∀ x∈K i, ‖x‖≤R) ∧
      0<h i ∧ |v i|≤1/2 ∧ |v i|≤ C*(h i)^(A-1) ∧
      ‖a i‖≤ C*(h i)^(A-1) ∧ |g i|≤ C*(h i)^A) →
    Tendsto (fun i => g i/(h i)^A) l (𝓝 D) →
    (∀ᶠ i in l, IsClosed (L i) ∧ Convex ℝ (L i) ∧ Bornology.IsBounded (L i) ∧
      (volume : Measure E) (L i) = (volume : Measure E) B ∧
      (∫ x : E, x ∂normalizedVolume (L i)) = 0) ∧
    Tendsto (fun i => H i/h i) l (𝓝 1) ∧
    Tendsto (fun i => G i/(H i)^A) l (𝓝 D)
  intro ht hBounds hRaw
  have hGeo : ∀ᶠ i in l, IsClosed (L i) ∧ Convex ℝ (L i) ∧ Bornology.IsBounded (L i) ∧
      (volume : Measure E) (L i) = (volume : Measure E) B ∧
      (∫ x : E, x ∂normalizedVolume (L i)) = 0 ∧
      |G i-g i|≤8*(v i)^2+16 * |v i| * |g i|+2*‖a i‖^2 := by
    filter_upwards [hBounds] with i hi
    rcases hi with ⟨hc,hcv,hb,hVol,_,_,hvhalf,_,_,_⟩
    obtain ⟨_,hLc,hLcv,hLb,hLv,hLa,hE⟩ :=
      actual_haar_geometric_normalization_error hd (K i) hc hcv hb hVol
    exact ⟨hLc,hLcv,hLb,hLv,hLa,hE hvhalf⟩
  have hScaleBounds : ∀ᶠ i in l, 0<h i ∧
      |v i|≤ C*(h i)^(A-1) ∧ |‖a i‖|≤ C*(h i)^(A-1) ∧
      |g i|≤ C*(h i)^A ∧
      |G i-g i|≤8*(v i)^2+16 * |v i| * |g i|+2*‖a i‖^2 := by
    filter_upwards [hBounds,hGeo] with i hi hj
    rcases hi with ⟨_,_,_,_,_,hp,_,hv,ha,hg⟩
    exact ⟨hp,hv,by simpa only [abs_of_nonneg (norm_nonneg (a i))] using ha,
      hg,hj.2.2.2.2.2⟩
  have hG : Tendsto (fun i => G i/(h i)^A) l (𝓝 D) :=
    SharpVolumeNormalization.normalizedDefect_preserves_limit hA hC ht hScaleBounds hRaw
  have hHBounds : ∀ᶠ i in l, 0<h i ∧ |H i-h i| ≤ ((8*R+2)*C)*(h i)^(A-1) := by
    filter_upwards [hBounds] with i hi
    rcases hi with ⟨hc,_,hb,hVol,hR,hpos,hvhalf,hv,ha,_⟩
    have hE := actual_haar_normalization_reference_hausdorff_le hd (K i)
      hc.measurableSet hb hVol R hR₀ hR
    have hΔ : |H i-h i| ≤ 8*R*|v i|+2*‖a i‖ := hE hvhalf
    refine ⟨hpos,?_⟩
    calc
      _ ≤ _ := hΔ
      _ ≤ 8*R*(C*(h i)^(A-1))+2*(C*(h i)^(A-1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
          (mul_le_mul_of_nonneg_left ha (by norm_num))
      _ = _ := by ring
  have hH : Tendsto (fun i => H i/h i) l (𝓝 1) :=
    SharpVolumeNormalization.normalizedHausdorff_ratio_limit hA ht hHBounds
  have hHpow : Tendsto (fun i => (H i/h i)^A) l (𝓝 1) := by
    simpa only [Real.one_rpow] using hH.rpow_const (p:=A) (Or.inl one_ne_zero)
  have hDiv := hG.div hHpow one_ne_zero
  rw [div_one] at hDiv
  have hQuot : Tendsto (fun i => G i/(H i)^A) l (𝓝 D) := by
    apply hDiv.congr'
    filter_upwards [hHBounds] with i hi
    change (G i/(h i)^A)/((H i/h i)^A) = G i/(H i)^A
    rw [Real.div_rpow (Metric.hausdorffDist_nonneg : 0≤H i) hi.1.le]
    exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hi.1 A).ne' _ _
  exact ⟨hGeo.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1⟩,
    hH,hQuot⟩

#print axioms actual_haar_witness_normalization_preserves_coefficient
end ConvexDistancePolar
