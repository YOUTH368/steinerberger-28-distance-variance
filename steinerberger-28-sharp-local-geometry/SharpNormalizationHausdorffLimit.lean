/- SPDX-License-Identifier: MIT -/
import SharpNormalizationHausdorff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Hausdorff distance to a fixed reference is 1-Lipschitz on the class
of nonempty bounded sets. -/
theorem hausdorffDist_reference_sub_le (K L B : Set E)
    (hKn : K.Nonempty) (hLn : L.Nonempty)
    (hKb : Bornology.IsBounded K) (hLb : Bornology.IsBounded L) :
    |hausdorffDist L B-hausdorffDist K B| ≤ hausdorffDist L K := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hKn hLn hKb hLb
  have hfin' := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hLn hKn hLb hKb
  have h₁ := Metric.hausdorffDist_triangle (u:=B) hfin
  have h₂ := Metric.hausdorffDist_triangle (u:=B) hfin'
  rw [hausdorffDist_comm (s:=K) (t:=L)] at h₁
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The reference-ball Hausdorff distance itself changes by at most the
linear volume and centroid corrections under exact Haar normalization. -/
theorem actual_haar_normalization_reference_hausdorff_le
    (hd : 2 ≤ Module.finrank ℝ E)
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (hVol : (volume : Measure E) K ≠ 0)
    (R : ℝ) (hR₀ : 0≤R) (hR : ∀ x∈K, ‖x‖≤R) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let v := (volume : Measure E).real K/V-1
    let a := ∫ x : E, x ∂normalizedVolume K
    let r := (1+v)^(1/d)
    let L := (fun x : E => a+r • x) ⁻¹' K
    |v|≤1/2 →
      |hausdorffDist L B-hausdorffDist K B| ≤ 8*R*|v|+2*‖a‖ := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let v := (volume : Measure E).real K/V-1
  let a := ∫ x : E, x ∂normalizedVolume K
  let r := (1+v)^(1/d)
  let L := (fun x : E => a+r • x) ⁻¹' K
  change |v|≤1/2 → |hausdorffDist L B-hausdorffDist K B| ≤ _
  intro hv
  obtain ⟨_,_,hLb,hLv,_⟩ := actual_haar_equalVolume_centered hd K hK hb hVol
  change Bornology.IsBounded L at hLb
  change (volume : Measure E) L=(volume : Measure E) B at hLv
  have hBvol : (volume : Measure E) B≠0 :=
    (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne'
  have hLn : L.Nonempty := by
    by_contra! he
    rw [he,measure_empty] at hLv
    exact hBvol hLv.symm
  have hKn : K.Nonempty := by
    by_contra! he
    exact hVol (by rw [he,measure_empty])
  exact (hausdorffDist_reference_sub_le K L B hKn hLn hb hLb).trans
    (actual_haar_normalization_hausdorff_le hd K R hR₀ hR hv)

#print axioms hausdorffDist_reference_sub_le
#print axioms actual_haar_normalization_reference_hausdorff_le
end ConvexDistancePolar

namespace SharpVolumeNormalization

/-- A linear Hausdorff correction of order h^(A-1) is negligible relative to h
when A>2. This is the denominator counterpart to normalizedDefect_preserves_limit. -/
theorem normalizedHausdorff_ratio_limit {ι : Type*} {l : Filter ι}
    {h H : ι→ℝ} {A C : ℝ} (hA : 2<A)
    (hh : Tendsto h l (𝓝 0))
    (hBounds : ∀ᶠ i in l, 0<h i ∧ |H i-h i| ≤ C*(h i)^(A-1)) :
    Tendsto (fun i => H i/h i) l (𝓝 1) := by
  have hbound : ∀ᶠ i in l, |H i/h i-1| ≤ C*(h i)^(A-2) := by
    filter_upwards [hBounds] with i hi
    have he : H i/h i-1 = (H i-h i)/h i := by field_simp [hi.1.ne']
    rw [he,abs_div,abs_of_pos hi.1]
    calc
      _ ≤ (C*(h i)^(A-1))/(h i) := div_le_div_of_nonneg_right hi.2 hi.1.le
      _ = _ := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hi.1.ne']
        congr 2
        ring
  have hp : Tendsto (fun i => (h i)^(A-2:ℝ)) l (𝓝 0) :=
    hh.rpow_const_nhds_zero (by linarith)
  have hT : Tendsto (fun i => C*(h i)^(A-2:ℝ)) l (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul C
  have hneg : Tendsto (fun i => -(C*(h i)^(A-2:ℝ))) l (𝓝 0) := by
    simpa using hT.neg
  have hE : Tendsto (fun i => H i/h i-1) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hT
      (hbound.mono fun _ hi => (abs_le.mp hi).1)
      (hbound.mono fun _ hi => (abs_le.mp hi).2)
  have hsum := hE.add (tendsto_const_nhds (x:=1))
  rw [zero_add] at hsum
  convert hsum using 1
  funext i
  ring

#print axioms normalizedHausdorff_ratio_limit
end SharpVolumeNormalization
