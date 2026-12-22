/- SPDX-License-Identifier: MIT -/
import ShellVarianceBorelOptimal

set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Pointwise
open VarianceCut DistanceVariancePolar VarianceSphereHeight VarianceDGeFive DistanceVarianceSet

namespace VarianceRadialError

section Generic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pairEvariance_map_positive_smul (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    pairEvariance (μ.map (fun x : E => r • x)) =
      ENNReal.ofReal (r^2) * pairEvariance μ := by
  let g : E → E := fun x => r • x
  have hg : Measurable g := by dsimp [g]; fun_prop
  let _ : IsProbabilityMeasure (μ.map g) := μ.isProbabilityMeasure_map hg.aemeasurable
  change pairEvariance (μ.map g) = _
  have hI : Integrable (fun z : E => ‖z‖^2) (μ.map g) ↔
      Integrable (fun z : E => ‖z‖^2) μ := by
    rw [integrable_map_measure (by fun_prop) hg.aemeasurable]
    change Integrable (fun x : E => ‖r • x‖^2) μ ↔ _
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hr.ne')) _
  have hP : Integrable (fun p : E × E => ‖p.1-p.2‖^2) ((μ.map g).prod (μ.map g)) ↔
      Integrable (fun p : E × E => ‖p.1-p.2‖^2) (μ.prod μ) :=
    (second_iff_pair_second (μ.map g)).symm.trans (hI.trans (second_iff_pair_second μ))
  rw [pairEvariance_eq, pairEvariance_eq]
  by_cases h : Integrable (fun p : E × E => ‖p.1-p.2‖^2) (μ.prod μ)
  · rw [if_pos h, if_pos (hP.mpr h), ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    exact pairDistanceVariance_map_positive_smul μ hr
  · rw [if_neg h, if_neg (fun h' => h (hP.mp h')), ENNReal.mul_top]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hr)

omit [FiniteDimensional ℝ E] in
theorem measurableSet_dilate {S : Set E} (hS : MeasurableSet S)
    {r : ℝ} (hr : 0 < r) : MeasurableSet (r • S) := by
  rw [← preimage_smul_inv₀ hr.ne']
  exact hS.preimage (measurable_const_smul _)

theorem volume_dilate (S : Set E) {r : ℝ} (hr : 0 < r) :
    (volume : Measure E) (r • S) =
      ENNReal.ofReal (r^Module.finrank ℝ E) * (volume : Measure E) S := by
  rw [Measure.addHaar_smul, abs_of_pos (pow_pos hr _)]

theorem uniformOn_map_positive_smul (v : ℝ≥0∞) (S : Set E)
    {r : ℝ} (hr : 0 < r) :
    (uniformOn v S).map (fun x : E => r • x) =
      uniformOn (ENNReal.ofReal (r^Module.finrank ℝ E) * v) (r • S) := by
  let T : E ≃ᵐ E := MeasurableEquiv.smul₀ r hr.ne'
  have hT : (T : E → E) = fun x : E => r • x := rfl
  have hpre : T ⁻¹' (r • S) = S := by
    ext x
    rw [mem_preimage, hT, mem_smul_set_iff_inv_smul_mem₀ hr.ne', inv_smul_smul₀ hr.ne']
  rw [← hT]
  unfold uniformOn
  rw [← hpre, ← T.measurableEmbedding.restrict_map, Measure.map_smul, hT,
    Measure.map_addHaar_smul volume hr.ne', abs_of_pos (inv_pos.mpr (pow_pos hr _)),
    ENNReal.ofReal_inv_of_pos (pow_pos hr _), smul_smul]
  rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)))
       (Or.inl ENNReal.ofReal_ne_top),mul_comm v⁻¹]
  rw [← hT, hpre]

end Generic

#print axioms pairEvariance_map_positive_smul
#print axioms measurableSet_dilate
#print axioms volume_dilate
#print axioms uniformOn_map_positive_smul

/-- Radius of a ball whose volume is the prescribed positive finite volume. -/
def volumeScaleRadius (n : ℕ) (v : ℝ≥0∞) : ℝ :=
  (v / unitBallVolume n).toReal ^ ((Module.finrank ℝ (Space n) : ℝ)⁻¹)

theorem volumeScaleRadius_properties (n : ℕ) (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    0 < volumeScaleRadius n v ∧
      v = ENNReal.ofReal ((volumeScaleRadius n v)^Module.finrank ℝ (Space n)) * unitBallVolume n := by
  let B := unitBallVolume n
  let d := Module.finrank ℝ (Space n)
  let w := v/B
  have hB : B ≠ 0 := (unit_volume_pos (Space := Space n)).ne'
  have hBt : B ≠ ∞ := (unit_volume_lt_top (Space := Space n)).ne
  have hd : 0 < d := by dsimp [d]; rw [finrank_space]; omega
  have hw0 : w ≠ 0 := (ENNReal.div_ne_zero).mpr ⟨hv,hBt⟩
  have hwt : w ≠ ∞ := ENNReal.div_ne_top hvt hB
  have hw : 0 < w.toReal := ENNReal.toReal_pos hw0 hwt
  change 0 < w.toReal^((d:ℝ)⁻¹) ∧ v = ENNReal.ofReal ((w.toReal^((d:ℝ)⁻¹))^d)*B
  refine ⟨Real.rpow_pos_of_pos hw _,?_⟩
  rw [Real.rpow_inv_natCast_pow hw.le hd.ne', ENNReal.ofReal_toReal hwt]
  exact (ENNReal.div_mul_cancel hB hBt).symm

/-- A dilation of the positive-volume-coordinate shell is exactly another shell. -/
theorem dilate_volumeShell (n : ℕ) {r : ℝ} (hr : 0 < r) (u w : ℝ) :
    r • volumeShell (Space n) u w =
      volumeShell (Space n) (r^Module.finrank ℝ (Space n)*u) (r^Module.finrank ℝ (Space n)*w) := by
  let d := Module.finrank ℝ (Space n)
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  change (u ≤ ‖r⁻¹ • x‖^d ∧ ‖r⁻¹ • x‖^d ≤ w) ↔
    (r^d*u ≤ ‖x‖^d ∧ ‖x‖^d ≤ r^d*w)
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mul_pow, inv_pow, ← div_eq_inv_mul]
  rw [le_div_iff₀ (pow_pos hr d), div_le_iff₀ (pow_pos hr d),mul_comm u,mul_comm w]

/-- Attained arbitrary-volume global minimum of the extended variance (including competitors
with infinite second moment). The attaining set is the dilation of an actual normalized optimum. -/
theorem arbitrary_volume_borel_optimum_eq_scaled_shellInf {n : ℕ} (hn : 5 ≤ n+1)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    ∃ u > 0, actualShellVariance n u = shellVarianceInf n ∧
      let r := volumeScaleRadius n v
      let S := r • volumeShell (Space n) u (u+1)
      let V := pairEvariance (uniformOn v S)
      0 < r ∧ MeasurableSet S ∧ (volume : Measure (Space n)) S = v ∧
        V = ENNReal.ofReal (r^2) * ENNReal.ofReal (shellVarianceInf n) ∧
        (∀ T : Set (Space n), MeasurableSet T → (volume : Measure (Space n)) T = v →
          V ≤ pairEvariance (uniformOn v T)) := by
  obtain ⟨u,hu,hInf,hmin,hvol,he⟩ := normalized_borel_optimum_eq_shellInf hn
  obtain ⟨hr,hscale⟩ := volumeScaleRadius_properties n v hv hvt
  let r := volumeScaleRadius n v
  let S₀ := volumeShell (Space n) u (u+1)
  let B := unitBallVolume n
  have hB : B ≠ 0 := (unit_volume_pos (Space := Space n)).ne'
  have hBt : B ≠ ∞ := (unit_volume_lt_top (Space := Space n)).ne
  let _ : IsProbabilityMeasure (uniformOn B S₀) := uniformOn_probability B S₀ hB hBt hvol
  have hS₀ : MeasurableSet S₀ := volumeShell_measurable _ _ _
  have hVeq : pairEvariance (uniformOn v (r • S₀)) =
      ENNReal.ofReal (r^2) * ENNReal.ofReal (shellVarianceInf n) := by
    change v = ENNReal.ofReal (r^Module.finrank ℝ (Space n))*B at hscale
    rw [hscale,← uniformOn_map_positive_smul B S₀ hr,pairEvariance_map_positive_smul _ hr,he]
  refine ⟨u,hu,hInf,hr,measurableSet_dilate hS₀ hr,?_,hVeq,?_⟩
  · rw [volume_dilate _ hr,hvol,← hscale]
  · intro T hT hvolT
    let T₀ := r⁻¹ • T
    let d := Module.finrank ℝ (Space n)
    have hr0 : r ≠ 0 := hr.ne'
    have hT₀ : MeasurableSet T₀ := measurableSet_dilate hT (inv_pos.mpr hr)
    have hpow : 0 < r^d := pow_pos hr _
    have hT₀vol : (volume : Measure (Space n)) T₀ = B := by
      change (volume : Measure (Space n)) (r⁻¹ • T) = B
      rw [volume_dilate T (inv_pos.mpr hr),hvolT,inv_pow,
        ENNReal.ofReal_inv_of_pos (pow_pos hr _)]
      change (ENNReal.ofReal (r^d))⁻¹ * v = B
      calc
        _ = (ENNReal.ofReal (r^d))⁻¹ * (ENNReal.ofReal (r^d)*B) :=
          congrArg (fun w : ℝ≥0∞ => (ENNReal.ofReal (r^d))⁻¹*w) hscale
        _ = B := ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hpow) ENNReal.ofReal_ne_top
    let _ : IsProbabilityMeasure (uniformOn B T₀) := uniformOn_probability B T₀ hB hBt hT₀vol
    have hback : r • T₀ = T := by dsimp [T₀]; rw [smul_smul,mul_inv_cancel₀ hr0,one_smul]
    have hTvar : pairEvariance (uniformOn v T) =
        ENNReal.ofReal (r^2) * pairEvariance (uniformOn B T₀) := by
      rw [← hback,hscale,← uniformOn_map_positive_smul B T₀ hr,pairEvariance_map_positive_smul _ hr]
    rw [hVeq,hTvar]
    gcongr
    exact hmin T₀ hT₀ hT₀vol

#print axioms volumeScaleRadius_properties
#print axioms dilate_volumeShell
#print axioms arbitrary_volume_borel_optimum_eq_scaled_shellInf


/-- Global arbitrary-volume optimizer and high-dimensional second-order error, scaled by
the square of the radius of the ball of the prescribed volume. Both shell radii are positive. -/
theorem arbitrary_volume_borel_optimal_value_taylor {n : ℕ} (hn : 1440 ≤ n+1)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    {z : ℝ} (hz : 0 < z) (hroot : ShellHighDimScalar.zcoth z = 3/2) :
    ∃ u > 0,
      let r := volumeScaleRadius n v
      let d := Module.finrank ℝ (Space n)
      let S := volumeShell (Space n) (r^d*u) (r^d*(u+1))
      let V := pairEvariance (uniformOn v S)
      let t : ℝ := 1/((n:ℝ)+1)
      0 < r ∧ 0 < r^d*u ∧ r^d*u < r^d*(u+1) ∧
      MeasurableSet S ∧ (volume : Measure (Space n)) S = v ∧ V ≠ ∞ ∧
      (∀ T : Set (Space n), MeasurableSet T → (volume : Measure (Space n)) T = v →
        V ≤ pairEvariance (uniformOn v T)) ∧
      |V.toReal-r^2*(t/2+t^2*(z^2-Real.log (2*Real.sinh z)-5/16))| ≤ 5000*r^2*t^3 := by
  obtain ⟨u,hu,hInf,hr,hS,hvol,he,hmin⟩ :=
    arbitrary_volume_borel_optimum_eq_scaled_shellInf (n:=n) (by omega) v hv hvt
  let r := volumeScaleRadius n v
  let d := Module.finrank ℝ (Space n)
  have heS := dilate_volumeShell n hr u (u+1)
  rw [heS] at hS hvol he hmin
  have hnn : 0 ≤ shellVarianceInf n := by
    rw [← hInf]
    let μ := volumeShellMeasure (Space n) u (u+1)
    have hμ := volumeShellMeasure_one_centered (Space n) hu.le
    let _ := hμ.probability
    change 0 ≤ pairVariance μ
    exact pairVariance_nonneg μ ((second_iff_pair_second μ).mp hμ.h₂)
  refine ⟨u,hu,hr,mul_pos (pow_pos hr _) hu,?_,hS,hvol,?_,hmin,?_⟩
  · exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hr _)
  · rw [he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · rw [he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg r),ENNReal.toReal_ofReal hnn,
      ← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
    have hb := shell_variance_inf_root_taylor hn hz hroot
    calc
      _ ≤ r^2*(5000*(1/((n:ℝ)+1))^3) := mul_le_mul_of_nonneg_left hb (sq_nonneg r)
      _ = _ := by ring

#print axioms arbitrary_volume_borel_optimal_value_taylor
end VarianceRadialError
