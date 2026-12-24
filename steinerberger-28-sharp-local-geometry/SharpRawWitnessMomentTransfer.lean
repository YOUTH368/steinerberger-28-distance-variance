/- SPDX-License-Identifier: MIT -/
import SharpRawWitnessVarianceTransfer
import SharpCalibratedRawWitness
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual equal-volume centered witness with radial moment at its own Hausdorff height. -/
theorem actual_raw_witness_moment_transfer
    (hd : 2≤Module.finrank ℝ E)
    (K : ℝ→Set E) {A C D : ℝ} (hA : 2<A) (hC : 0≤C) :
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let σ (h:ℝ) := (volume : Measure E).real ((K h\B)∪(B\K h))/V
    let g (h:ℝ) := V⁻¹*((∫ x:E in K h, ‖x‖^2-1)-(∫ x:E in B, ‖x‖^2-1))
    (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (K h) ∧ Convex ℝ (K h) ∧
      Bornology.IsBounded (K h) ∧ (volume : Measure E) (K h)≠0 ∧
      (∀ x∈K h, ‖x‖≤2) ∧ hausdorffDist (K h) B=h ∧ σ h≤C*h^(A-1)) →
    Tendsto (fun h:ℝ=>g h/h^A) (𝓝[>] 0) (𝓝 D) →
    ∃ L : ℝ→Set E,
      (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (L h) ∧ Convex ℝ (L h) ∧
        Bornology.IsBounded (L h) ∧ (volume : Measure E) (L h)=volume B ∧
        (∫ x:E,x ∂normalizedVolume (L h))=0 ∧ 0<hausdorffDist (L h) B) ∧
      Tendsto (fun h=>hausdorffDist (L h) B/h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h=>((∫ x:E,‖x‖^2 ∂normalizedVolume (L h))-(∫ x:E,‖x‖^2 ∂normalizedVolume B))/
        (hausdorffDist (L h) B)^A) (𝓝[>] 0) (𝓝 D) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let β := (unitBallProb : Measure E)
  let σ (h:ℝ) := (volume : Measure E).real ((K h\B)∪(B\K h))/V
  let g (h:ℝ) := V⁻¹*((∫ x:E in K h, ‖x‖^2-1)-(∫ x:E in B, ‖x‖^2-1))
  let v (h:ℝ) := (volume : Measure E).real (K h)/V-1
  let a (h:ℝ) := ∫ x:E,x ∂normalizedVolume (K h)
  let r (h:ℝ) := (1+v h)^(1/d)
  let L (h:ℝ) := (fun x:E=>a h+r h•x) ⁻¹' K h
  let H (h:ℝ) := hausdorffDist (L h) B
  let G (h:ℝ) := (∫ x:E,‖x‖^2 ∂normalizedVolume (L h))-(∫ x:E,‖x‖^2 ∂β)
  intro hRaw hMoment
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
  have hHpos : ∀ᶠ h:ℝ in 𝓝[>] 0, 0<H h := by
    filter_upwards [hPos, hRatio'.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with h hp hr
    simpa only [zero_mul] using (lt_div_iff₀ hp).mp hr
  exact ⟨L, by filter_upwards [hGeo,hHpos] with h hg hp; exact ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2,hp⟩,hRatio',hGlim⟩
end ConvexDistancePolar
#print axioms ConvexDistancePolar.actual_raw_witness_moment_transfer
