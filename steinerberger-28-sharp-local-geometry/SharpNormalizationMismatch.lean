/- SPDX-License-Identifier: MIT -/
import SharpNormalizationHausdorff
import SharpHaarMismatchIntegral
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pow_one_add_small (n : ℕ) {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    (1+t)^n-1 ≤ ((2:ℝ)^n-1)*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (1+t)^n≤(2:ℝ)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [pow_succ,pow_succ]
    nlinarith only [ih, mul_le_mul_of_nonneg_right hp ht]

/-- An affine volume normalization does not create a large new mismatch:
the new outward mismatch is bounded by the raw outward mismatch plus
the volume of a thin concentric annulus. -/
theorem affine_normalization_mismatch_bound
    (K : Set E) (hK : MeasurableSet K) (hbK : Bornology.IsBounded K) (a : E) {r η : ℝ}
    (hr : 0<r) (hη : 0≤η) (hη1 : η≤1)
    (hdisp : |r⁻¹-1|+r⁻¹*‖a‖≤η)
    (hscale : (r^(Module.finrank ℝ E))⁻¹≤2) :
    let B := closedBall (0:E) 1
    let L := (fun x : E => a+r • x) ⁻¹' K
    (volume : Measure E).real (L\B) ≤
      2*(volume : Measure E).real (K\B)+
      ((2:ℝ)^(Module.finrank ℝ E)-1)*η*(volume : Measure E).real B := by
  dsimp only
  let B := closedBall (0:E) 1
  let f := fun x : E => a+r • x
  let L := f ⁻¹' K
  let J := closedBall (0:E) (1+η)\B
  let A := f ⁻¹' (K\B)
  have hsub : L\B⊆A∪J := by
    intro x hx
    by_cases hb : f x∈B
    · right
      refine ⟨?_,hx.2⟩
      have hfx : ‖f x‖≤1 := by simpa only [B,mem_closedBall,dist_zero_right] using hb
      have he : x-f x = (r⁻¹-1) • f x-r⁻¹ • a := by
        dsimp [f]
        rw [smul_add,smul_smul,sub_mul,one_mul,inv_mul_cancel₀ hr.ne',sub_smul,one_smul]
        module
      have hd : ‖x-f x‖≤η := by
        rw [he]
        calc
          _ ≤ ‖(r⁻¹-1) • f x‖+‖r⁻¹ • a‖ := norm_sub_le _ _
          _ ≤ |r⁻¹-1|+r⁻¹*‖a‖ := by
            rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hr)]
            exact add_le_add_left (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfx (abs_nonneg (r⁻¹-1))) _
          _ ≤ η := hdisp
      rw [mem_closedBall,dist_zero_right]
      have ht := norm_add_le (x-f x) (f x)
      rw [sub_add_cancel] at ht
      linarith
    · exact Or.inl ⟨hx.1,hb⟩
  have hA : (volume : Measure E) A =
      ENNReal.ofReal ((r^(Module.finrank ℝ E))⁻¹) * volume (K\B) :=
    volume_affinity_preimage _ (hK.diff isClosed_closedBall.measurableSet) a r hr
  have hJ : (volume : Measure E).real J =
      ((1+η)^(Module.finrank ℝ E)-1)*(volume : Measure E).real B := by
    have hBsub : B⊆closedBall (0:E) (1+η) := closedBall_subset_closedBall (by linarith)
    unfold J
    rw [measureReal_sdiff (μ := (volume : Measure E)) hBsub isClosed_closedBall.measurableSet
      measure_closedBall_lt_top.ne,
      Measure.addHaar_real_closedBall' volume 0 (by positivity : 0≤1+η)]
    ring
  have hKfin : (volume : Measure E) (K\B)≠∞ := measure_ne_top_of_subset sdiff_subset hbK.measure_lt_top.ne
  have hAfin : (volume : Measure E) A≠∞ := by
    rw [hA]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin
  have hJfin : (volume : Measure E) J≠∞ := measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  have hfin : (volume : Measure E) (A∪J)≠∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hAfin,hJfin⟩) (measure_union_le _ _)
  have hle : (volume : Measure E).real (L\B) ≤ (volume : Measure E).real A+(volume : Measure E).real J := by
    apply (ENNReal.toReal_mono hfin (measure_mono hsub)).trans
    exact measureReal_union_le _ _
  have hAb : (volume : Measure E).real A ≤ 2*(volume : Measure E).real (K\B) := by
    unfold Measure.real
    rw [hA,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le _))]
    gcongr
  rw [hJ] at hle
  exact hle.trans (add_le_add hAb (mul_le_mul_of_nonneg_right (pow_one_add_small _ hη hη1) ENNReal.toReal_nonneg))

end ConvexDistancePolar
#print axioms ConvexDistancePolar.pow_one_add_small
#print axioms ConvexDistancePolar.affine_normalization_mismatch_bound
