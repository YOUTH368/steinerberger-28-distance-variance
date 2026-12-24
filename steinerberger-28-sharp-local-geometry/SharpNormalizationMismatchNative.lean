/- SPDX-License-Identifier: MIT -/
import SharpRawMismatch
import SharpNormalizationNativeLimit
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The native equal-volume recentering and scaling preserves the order of
the mismatch mass, with a dimension dependent explicit multiplier. -/
theorem actual_normalized_mismatch_linear
    (hd : 2≤Module.finrank ℝ E)
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (hVol : (volume : Measure E) K≠0)
    (hSupp : ∀ x∈K, ‖x‖≤2) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let σ := (volume : Measure E).real ((K\B)∪(B\K))/V
    let v := (volume : Measure E).real K/V-1
    let a := ∫ x : E, x ∂normalizedVolume K
    let r := (1+v)^(1/d)
    let L := (fun x : E => a+r • x) ⁻¹' K
    σ≤1/16 →
      (∀ x∈L, ‖x‖≤6) ∧
      (volume : Measure E).real (L\B)/V ≤
        (2+16*((2:ℝ)^(Module.finrank ℝ E)-1))*σ := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let σ := (volume : Measure E).real ((K\B)∪(B\K))/V
  let v := (volume : Measure E).real K/V-1
  let a := ∫ x : E, x ∂normalizedVolume K
  let r := (1+v)^(1/d)
  let L := (fun x : E => a+r • x) ⁻¹' K
  intro hσ
  have hσ' : σ≤1/16 := hσ
  have hσ0 : 0≤σ := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  obtain ⟨hv,ha⟩ := raw_mismatch_bounds K hK hb hVol (by norm_num : (1:ℝ)≤2) hSupp
  change |v|≤σ at hv
  have ha' : ‖a‖≤4*σ := by
    simpa only [show (2:ℝ)*2=4 by norm_num] using ha (by linarith)
  have hvhalf : |v|≤1/2 := by linarith
  have hd' : 2≤d := by
    change 2≤(Module.finrank ℝ E:ℝ)
    exact_mod_cast hd
  have hvp : 0<1+v := by linarith [(abs_le.mp hvhalf).1]
  have hr : 0<r := Real.rpow_pos_of_pos hvp _
  have hq₀ : 0≤1/d := by positivity
  have hq₁ : 1/d≤1 := (div_le_one (by linarith : 0<d)).mpr (by linarith)
  have hri : r⁻¹=(1+v)^(-(1/d):ℝ) := by unfold r; rw [Real.rpow_neg hvp.le]
  have h₁ : |r⁻¹-1|≤8*|v| := by
    rw [hri]; exact SharpVolumeNormalization.smallPower_linear hq₀ hq₁ hvhalf
  have h₂ : r⁻¹≤2 := by
    rw [hri]; exact SharpVolumeNormalization.smallPower_le_two hq₀ hq₁ hvhalf
  have hdisp : |r⁻¹-1|+r⁻¹*‖a‖≤16*σ := by
    have hh := mul_le_mul_of_nonneg_right h₂ (norm_nonneg a)
    linarith
  have hpow : r^(Module.finrank ℝ E)=1+v := by
    change ((1+v)^(1/d:ℝ))^(Module.finrank ℝ E)=_
    rw [←Real.rpow_mul_natCast hvp.le]
    have he : (1/d)*(Module.finrank ℝ E:ℝ)=1 := by change 1/d*d=1; field_simp
    rw [he,Real.rpow_one]
  have hscale : (r^(Module.finrank ℝ E))⁻¹≤2 := by
    rw [hpow,inv_eq_one_div]
    apply (div_le_iff₀ hvp).mpr
    linarith [(abs_le.mp hvhalf).1]
  have hBvol : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos (volume : Measure E) 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hf : ∀ x∈L, ‖x‖≤6 := by
    intro x hx
    have hh : a+r•x∈K := hx
    have he : x=r⁻¹ • ((a+r•x)-a) := by
      rw [add_comm a,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    calc
      ‖x‖ = ‖r⁻¹ • ((a+r•x)-a)‖ := congrArg norm he
      _ = r⁻¹ * ‖(a+r•x)-a‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      _ ≤ r⁻¹*(2+‖a‖) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add_left (hSupp _ hh) _)) (inv_nonneg.mpr hr.le)
      _ ≤ 2*(2+‖a‖) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ ≤ 6 := by linarith
  refine ⟨hf,?_⟩
  have hh := affine_normalization_mismatch_bound K hK hb a hr (by positivity : 0≤16*σ)
    (by linarith : 16*σ≤1) hdisp hscale
  change (volume : Measure E).real (L\B)≤_ at hh
  have hraw : (volume : Measure E).real (K\B)≤(volume : Measure E).real ((K\B)∪(B\K)) := by
    have hfin : (volume : Measure E) ((K\B)∪(B\K))≠∞ :=
      measure_ne_top_of_subset (union_subset_union sdiff_subset sdiff_subset)
        ((hb.union (isBounded_closedBall : Bornology.IsBounded B)).measure_lt_top.ne)
    exact ENNReal.toReal_mono hfin (measure_mono subset_union_left)
  change (volume : Measure E).real (L\B)/V≤(2+16*((2:ℝ)^(Module.finrank ℝ E)-1))*σ
  apply (div_le_iff₀ hBvol).mpr
  have hs : σ*V=(volume : Measure E).real ((K\B)∪(B\K)) := by unfold σ; field_simp [hBvol.ne']
  calc
    _ ≤ 2*((volume : Measure E).real (K\B))+((2:ℝ)^(Module.finrank ℝ E)-1)*(16*σ)*V := hh
    _ ≤ 2*((volume : Measure E).real ((K\B)∪(B\K)))+((2:ℝ)^(Module.finrank ℝ E)-1)*(16*σ)*V :=
      add_le_add_left (mul_le_mul_of_nonneg_left hraw (by norm_num : (0:ℝ)≤2)) _
    _ = _ := by rw [←hs]; ring
end ConvexDistancePolar
#print axioms ConvexDistancePolar.actual_normalized_mismatch_linear
