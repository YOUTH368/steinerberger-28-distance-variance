/- SPDX-License-Identifier: MIT -/
import SharpNormalizationMismatchNative
import SymmetricCentroid
import SharpVarianceCoefficientExact
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Raw native geometric witness with mismatch O(h^(A−1)) and radial
defect coefficient D produces a true equal-volume, centered convex
variance witness, with its actual Hausdorff distance asymptotic to h.
No analytic differentiability assumption is needed. -/
theorem actual_symmetric_raw_witness_variance_transfer
    (hd : 2≤Module.finrank ℝ E) (e:E) (he:‖e‖=1)
    (K : ℝ→Set E) {A C D : ℝ} (hA : 2<A) (hC : 0≤C) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let β := (unitBallProb : Measure E)
    let M := VarianceCut.innerSpaceMean β β
    let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
    let σ (h:ℝ) := (volume : Measure E).real ((K h\B)∪(B\K h))/V
    let g (h:ℝ) := V⁻¹*((∫ x:E in K h, ‖x‖^2-1)-(∫ x:E in B, ‖x‖^2-1))
    (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (K h) ∧ Convex ℝ (K h) ∧
      Bornology.IsBounded (K h) ∧ (volume : Measure E) (K h)≠0 ∧
      (∀ x∈K h, ‖x‖≤2) ∧ hausdorffDist (K h) B=h ∧ σ h≤C*h^(A-1)) →
    (∀ᶠ h:ℝ in 𝓝[>] 0,∀ x∈K h,-x∈K h) →
    Tendsto (fun h:ℝ=>g h/h^A) (𝓝[>] 0) (𝓝 D) →
    ∃ L : ℝ→Set E,
      (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (L h) ∧ Convex ℝ (L h) ∧
        Bornology.IsBounded (L h) ∧ (volume : Measure E) (L h)=volume B ∧
        (∫ x:E,x ∂normalizedVolume (L h))=0 ∧ 0<hausdorffDist (L h) B ∧ (∀ x∈L h,-x∈L h)) ∧
      Tendsto (fun h=>hausdorffDist (L h) B/h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h=>(VarianceCut.pairDistanceVariance (normalizedVolume (L h))-
        VarianceCut.pairDistanceVariance β)/(hausdorffDist (L h) B)^A)
        (𝓝[>] 0) (𝓝 (k*D)) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let β := (unitBallProb : Measure E)
  let M := VarianceCut.innerSpaceMean β β
  let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
  let σ (h:ℝ) := (volume : Measure E).real ((K h\B)∪(B\K h))/V
  let g (h:ℝ) := V⁻¹*((∫ x:E in K h, ‖x‖^2-1)-(∫ x:E in B, ‖x‖^2-1))
  let v (h:ℝ) := (volume : Measure E).real (K h)/V-1
  let a (h:ℝ) := ∫ x:E,x ∂normalizedVolume (K h)
  let r (h:ℝ) := (1+v h)^(1/d)
  let L (h:ℝ) := (fun x:E=>a h+r h•x) ⁻¹' K h
  let H (h:ℝ) := hausdorffDist (L h) B
  let G (h:ℝ) := (∫ x:E,‖x‖^2 ∂normalizedVolume (L h))-(∫ x:E,‖x‖^2 ∂β)
  let Δ (h:ℝ) := (volume : Measure E).real (L h\B)/V
  let T := 2+16*((2:ℝ)^(Module.finrank ℝ E)-1)
  intro hRaw hSym hMoment
  change Tendsto (fun h:ℝ=>g h/h^A) (𝓝[>] 0) (𝓝 D) at hMoment
  have hPos : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ),0<h := self_mem_nhdsWithin
  have ht : Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hσsmall : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ), σ h≤1/16 := by
    have hz := (ht.rpow_const_nhds_zero (show 0<A-1 by linarith)).const_mul C
    rw [mul_zero] at hz
    filter_upwards [hRaw,hz.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/16))] with h hh hp
    exact hh.2.2.2.2.2.2.trans hp.le
  have hgBound : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ), |g h| ≤ (|D|+1)*h^A := by
    filter_upwards [hPos,hMoment.abs.eventually (Iio_mem_nhds (show |D| < |D|+1 by linarith))] with h hp hm
    have hpow : 0<h^A := Real.rpow_pos_of_pos hp _
    have he : |g h/h^A|=|g h|/h^A := by rw [abs_div,abs_of_pos hpow]
    rw [he] at hm
    exact (div_le_iff₀ hpow).mp hm.le
  let C₀ := 4*C+ |D|+1
  have hC₀ : 0≤C₀ := by unfold C₀; positivity
  have hScale : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ),
      IsClosed (K h) ∧ Convex ℝ (K h) ∧ Bornology.IsBounded (K h) ∧
      (volume : Measure E) (K h)≠0 ∧ (∀ x∈K h, ‖x‖≤2) ∧
      0<hausdorffDist (K h) B ∧ |v h|≤1/2 ∧
      |v h|≤C₀*(hausdorffDist (K h) B)^(A-1) ∧
      ‖a h‖≤C₀*(hausdorffDist (K h) B)^(A-1) ∧
      |g h|≤C₀*(hausdorffDist (K h) B)^A := by
    filter_upwards [hRaw,hPos,hσsmall,hgBound] with h hk hp hs hg
    rcases hk with ⟨hcl,hcv,hb,hvol,hR,hHaus,hσ⟩
    obtain ⟨hv,ha⟩ := raw_mismatch_bounds (K h) hcl.measurableSet hb hvol (by norm_num : (1:ℝ)≤2) hR
    change |v h|≤σ h at hv
    have ha' : ‖a h‖≤4*σ h := by
      simpa only [show (2:ℝ)*2=4 by norm_num] using ha (by linarith)
    rw [hHaus]
    refine ⟨hcl,hcv,hb,hvol,hR,hp,by linarith,?_,?_,?_⟩
    · exact hv.trans (hσ.trans (mul_le_mul_of_nonneg_right (by unfold C₀; linarith [abs_nonneg D]) (Real.rpow_nonneg hp.le _)))
    · have hmul := mul_le_mul_of_nonneg_left hσ (by norm_num : (0:ℝ)≤4)
      exact ha'.trans (hmul.trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (by unfold C₀; linarith [abs_nonneg D]) (Real.rpow_nonneg hp.le _)))
    · exact hg.trans (mul_le_mul_of_nonneg_right (by unfold C₀; linarith) (Real.rpow_nonneg hp.le _))
  have hHraw : Tendsto (fun h:ℝ=>hausdorffDist (K h) B) (𝓝[>] 0) (𝓝 0) := by
    apply ht.congr'
    exact hRaw.mono fun _ hk=>hk.2.2.2.2.2.1.symm
  have hMomentRaw : Tendsto (fun h:ℝ=>g h/(hausdorffDist (K h) B)^A) (𝓝[>] 0) (𝓝 D) := by
    apply hMoment.congr'
    filter_upwards [hRaw] with h hk
    rw [hk.2.2.2.2.2.1]
  obtain ⟨hGeo,hRatio,hGlim⟩ := actual_haar_witness_normalization_preserves_coefficient hd K
    hA hC₀ (by norm_num : (0:ℝ)≤2) hHraw hScale hMomentRaw
  have hRatio' : Tendsto (fun h:ℝ=>H h/h) (𝓝[>] 0) (𝓝 1) := by
    apply hRatio.congr'
    filter_upwards [hRaw] with h hk
    rw [hk.2.2.2.2.2.1]
  have hH : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have hh := hRatio'.mul ht
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hPos] with h hp
    exact div_mul_cancel₀ _ hp.ne'
  have hComparable : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ),0<H h ∧ h≤2*H h := by
    filter_upwards [hPos,hRatio'.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2<1))] with h hp hRat
    have hh := (lt_div_iff₀ hp).mp hRat
    constructor <;> linarith
  have hGlim' : Tendsto (fun h:ℝ=>G h/(H h)^A) (𝓝[>] 0) (𝓝 D) := by
    exact hGlim
  have hGU : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ), G h≤(|D|+1)*(H h)^A := by
    filter_upwards [hComparable,hGlim'.eventually (Iio_mem_nhds (show D < |D|+1 by linarith [le_abs_self D]))] with h hc hg
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hc.1 _)).mp hg.le
  have hGnon : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ), 0≤G h := by
    obtain ⟨δ,hδ,hLocal⟩ := actual_convex_variance_local_explicitLeadingFactor hd e he (by norm_num : (0:ℝ)<1)
    filter_upwards [hGeo,hH.eventually (Iio_mem_nhds hδ)] with h hg hsmall
    exact (hLocal (L h) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2 hsmall).1
  have hDelta : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ),
      (∀ x∈L h, ‖x‖≤6) ∧ |Δ h|≤T*C*(2:ℝ)^(A-1)*(H h)^(A-1) := by
    filter_upwards [hRaw,hσsmall,hComparable,hPos] with h hk hs hcomp hp
    obtain ⟨hS,hΔ⟩ := actual_normalized_mismatch_linear hd (K h) hk.1.measurableSet
      hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2.1 hs
    refine ⟨hS,?_⟩
    change Δ h≤T*σ h at hΔ
    have hT : 0≤T := by unfold T; have ht := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=Module.finrank ℝ E); linarith
    rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg : 0≤Δ h)]
    calc
      _ ≤ T*σ h := hΔ
      _ ≤ T*(C*h^(A-1)) := mul_le_mul_of_nonneg_left hk.2.2.2.2.2.2 hT
      _ ≤ T*(C*(2*H h)^(A-1)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hcomp.2 (by linarith : 0≤A-1)) hC) hT
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hcomp.1.le]; ring
  let C₁ := |D|+1+T*C*(2:ℝ)^(A-1)
  have hT : 0≤T := by unfold T; have ht := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=Module.finrank ℝ E); linarith
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hBounds : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ), IsClosed (L h) ∧ Convex ℝ (L h) ∧
      Bornology.IsBounded (L h) ∧ (volume : Measure E) (L h)=volume B ∧
      (∫ x:E,x ∂normalizedVolume (L h))=0 ∧
      (∀ x∈L h, ‖x‖≤6) ∧ 0<H h ∧ 0≤G h ∧
      G h≤C₁*(H h)^A ∧ |Δ h|≤C₁*(H h)^(A-1) := by
    filter_upwards [hGeo,hComparable,hGU,hGnon,hDelta] with h hgeo hp hgu hgn hdel
    refine ⟨hgeo.1,hgeo.2.1,hgeo.2.2.1,hgeo.2.2.2.1,hgeo.2.2.2.2,hdel.1,hp.1,hgn,
      hgu.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.1.le _)),
      hdel.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.1.le _))⟩
    · unfold C₁
      have hh : 0≤T*C*(2:ℝ)^(A-1) := by positivity
      linarith
    · unfold C₁; linarith [abs_nonneg D]
  have hFinal := actual_convex_variance_witness_limit_explicitFactor hd e he L hA hC₁
      (by norm_num : (1:ℝ)≤6) hH hBounds hGlim'
  have hLSym : ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ x∈L h,-x∈L h := by
    filter_upwards [hRaw,hSym] with h hk hs
    have hzero : a h=0 := centrally_symmetric_centroid_zero (K h) hk.1.measurableSet hs
    intro x hx
    change a h+r h • x ∈ K h at hx
    change a h+r h • (-x) ∈ K h
    rw [hzero,zero_add] at hx ⊢
    rw [smul_neg]
    exact hs _ hx
  refine ⟨L,?_,hRatio',hFinal⟩
  filter_upwards [hBounds,hLSym] with h hx hs
  exact ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1,hx.2.2.2.2.2.2.1,hs⟩
end ConvexDistancePolar
#print axioms ConvexDistancePolar.actual_symmetric_raw_witness_variance_transfer
