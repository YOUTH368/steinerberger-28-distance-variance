/- SPDX-License-Identifier: MIT -/
import CompletedMainFromUnit
import CanonicalPlanarNative
import UnitSharpIsometry

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Explicit positive planar dimension-only coefficient. -/
def planarSharpCoefficient : ℝ := (1-(128/(45*Real.pi))^2)/Real.pi

theorem planarSharpCoefficient_pos : 0 < planarSharpCoefficient := by
  have hd : 0 < 45*Real.pi := by positivity
  have hlt : (128:ℝ)/(45*Real.pi) < 1 :=
    (div_lt_one hd).mpr (by linarith [Real.pi_gt_three])
  have hpos : 0 < (128:ℝ)/(45*Real.pi) := by positivity
  unfold planarSharpCoefficient
  apply div_pos _ Real.pi_pos
  nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < 1 + (128:ℝ)/(45*Real.pi))]

/-- In every dimension-two real Euclidean ambient, the actual volume of
the closed disk of nonnegative radius r is π r². -/
theorem closedBall_volume_dim_two (hd : Module.finrank ℝ E=2) (r : ℝ) (hr : 0≤r) :
    (volume : Measure E) (closedBall (0:E) r)=ENNReal.ofReal (Real.pi*r^2) := by
  let L : E ≃ₗᵢ[ℝ] ℂ := sameFinrankIsometry (by simp [hd])
  have hpre : L ⁻¹' closedBall (0:ℂ) r = closedBall (0:E) r := by
    simpa only [L.map_zero] using closedBall_preimage_isometry L (0:E) r
  rw [←hpre,L.measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    Complex.volume_closedBall,←ENNReal.ofReal_pow hr,←ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi,←ENNReal.ofReal_mul (sq_nonneg r),mul_comm]

/-- The exact original planar result gives the literal actual sharp
extended infimum for every positive finite physical area. -/
theorem fixedSharpValue_planar (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞) :
    fixedSharpValue (E:=ℂ) v = ENNReal.ofReal (planarSharpCoefficient*v.toReal) := by
  let r := Real.sqrt (v.toReal/Real.pi)
  have hq : 0 < v.toReal/Real.pi := div_pos (ENNReal.toReal_pos hv hvt) Real.pi_pos
  have hr : 0<r := Real.sqrt_pos.2 hq
  have hV : (volume : Measure ℂ) (closedBall (0:ℂ) r)=v := by
    have hr2 : r^2=v.toReal/Real.pi := Real.sq_sqrt hq.le
    rw [closedBall_volume_dim_two (E:=ℂ) (by simp) r hr.le,
      hr2,
      show Real.pi*(v.toReal/Real.pi)=v.toReal by field_simp [Real.pi_ne_zero],
      ENNReal.ofReal_toReal hvt]
  have hh (S : Set ℂ) (hSm : MeasurableSet S) (hSv : (volume : Measure ℂ) S=v) :
      ENNReal.ofReal (planarSharpCoefficient*v.toReal) ≤
        pairExtendedVariance (fixedUniform v S) ∧
      (pairExtendedVariance (fixedUniform v S)=ENNReal.ofReal (planarSharpCoefficient*v.toReal) ↔
        ∃ z : ℂ, S=ᵐ[(volume : Measure ℂ)] closedBall z r) := by
    have hS0 : (volume : Measure ℂ) S≠0 := by simpa only [hSv] using hv
    have hST : (volume : Measure ℂ) S≠∞ := by simpa only [hSv] using hvt
    have hh' := NativeLow.DiskMeanProof.planar_area_evariance_sharp_iff S hSm hS0 hST
    dsimp only at hh'
    rw [Measure.real,hSv] at hh'
    rw [fixedUniform_eq_planarNative v S hSv]
    unfold pairExtendedVariance
    refine ⟨hh'.1,?_⟩
    constructor
    · intro he
      exact hh'.2.mp he.symm
    · intro ht
      exact (hh'.2.mpr ht).symm
  let B : Set ℂ := closedBall 0 r
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hBval : pairExtendedVariance (fixedUniform v B)=
      ENNReal.ofReal (planarSharpCoefficient*v.toReal) :=
    (hh B hBm hV).2.mpr ⟨0,Filter.EventuallyEq.rfl⟩
  have hopt (S : Set ℂ) (hSm : MeasurableSet S) (hSv : (volume : Measure ℂ) S=v) :
      pairExtendedVariance (fixedUniform v B)≤pairExtendedVariance (fixedUniform v S) := by
    rw [hBval]
    exact (hh S hSm hSv).1
  rw [fixedSharpValue_eq_of_min v B hBm hV hopt,hBval]

theorem fixedSharpValue_dim_two (hd : Module.finrank ℝ E=2)
    (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞) :
    fixedSharpValue (E:=E) v = ENNReal.ofReal (planarSharpCoefficient*v.toReal) := by
  rw [fixedSharpValue_eq_finrank (E:=E) (F:=ℂ) (by simp [hd]) v hv hvt]
  exact fixedSharpValue_planar v hv hvt

theorem fixedSharpCompletedValue_dim_two (hd : Module.finrank ℝ E=2)
    (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞) :
    fixedSharpCompletedValue (E:=E) v =
      ENNReal.ofReal (planarSharpCoefficient*v.toReal) := by
  rw [fixedSharpCompletedValue_eq v,fixedSharpValue_dim_two hd v hv hvt]

theorem completed_unitSharpCoefficient_dim_two (hd : Module.finrank ℝ E=2) :
    (fixedSharpCompletedValue (E:=E) 1).toReal=planarSharpCoefficient := by
  rw [fixedSharpCompletedValue_dim_two hd 1 one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one,mul_one,ENNReal.toReal_ofReal planarSharpCoefficient_pos.le]

/-- Unconditional exact fixed-volume planar theorem, in every dimension-two
real Euclidean ambient, including all Lebesgue-completed measurable
regions of prescribed area v>0 finite. Equality is exactly the translated
disk of radius sqrt(v/π), modulo null sets. No moment hypothesis on competitors. -/
theorem fixedVolumeCompletedMain_dim_two (hd : Module.finrank ℝ E=2) :
    ∀ v : ℝ≥0∞, v≠0 → v≠∞ →
      fixedSharpCompletedValue (E:=E) v=ENNReal.ofReal (planarSharpCoefficient*v.toReal) ∧
      fixedCompetitor v (closedBall (0:E) (Real.sqrt (v.toReal/Real.pi))) ∧
      pairExtendedVariance
        (fixedUniform v (closedBall (0:E) (Real.sqrt (v.toReal/Real.pi)))) =
          ENNReal.ofReal (planarSharpCoefficient*v.toReal) ∧
      ∀ S : Set E, NullMeasurableSet S (volume : Measure E) →
        (volume : Measure E) S=v →
        ENNReal.ofReal (planarSharpCoefficient*v.toReal) ≤
          pairExtendedVariance (fixedUniform v S) ∧
        (pairExtendedVariance (fixedUniform v S)=ENNReal.ofReal (planarSharpCoefficient*v.toReal) ↔
          ∃ z : E, S=ᵐ[(volume : Measure E)] closedBall z (Real.sqrt (v.toReal/Real.pi))) := by
  have hdpos : 0 < Module.finrank ℝ E := by omega
  have hunit := canonicalShapeAt_dim_two (E:=E) 1 one_ne_zero ENNReal.one_ne_top hd
  obtain ⟨c,_,_,hm⟩ := fixedVolumeCompletedMain_of_unit hdpos hunit
  intro v hv hvt
  obtain ⟨hval,a,b,_,hab,hphase,hB,hBval,hmin,_⟩ := hm v hv hvt
  have hval' := fixedSharpCompletedValue_dim_two hd v hv hvt
  have hC := hval.symm.trans hval'
  rw [hC] at hBval hmin
  have ha0 : a=0 := hphase.mpr (by omega)
  subst a
  let r := Real.sqrt b
  have hr : 0<r := Real.sqrt_pos.2 hab
  have hs : r^2=b := Real.sq_sqrt hab.le
  have hsh : squaredShell (E:=E) 0 b = closedBall (0:E) r := by
    simpa only [hs] using squaredShell_zero_eq_closedBall (E:=E) r hr.le
  rw [hsh] at hB hBval hmin
  have hvr := (closedBall_volume_dim_two hd r hr.le).symm.trans hB.2.1
  have hreal := congrArg ENNReal.toReal hvr
  rw [ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*r^2)] at hreal
  have hb : b=v.toReal/Real.pi := by
    rw [←hs]
    exact (eq_div_iff Real.pi_ne_zero).mpr (by rw [mul_comm]; exact hreal)
  have hR : r=Real.sqrt (v.toReal/Real.pi) := by
    change Real.sqrt b = _
    rw [hb]
  rw [hR] at hB hBval hmin
  refine ⟨hval',hB,hBval,?_⟩
  intro S hSm hSv
  obtain ⟨hl,he⟩ := hmin S hSm hSv
  exact ⟨hl,by simpa only [translated_closedBall_preimage] using he⟩

#print axioms planarSharpCoefficient_pos
#print axioms closedBall_volume_dim_two
#print axioms fixedSharpValue_planar
#print axioms fixedSharpValue_dim_two
#print axioms fixedSharpCompletedValue_dim_two
#print axioms completed_unitSharpCoefficient_dim_two
#print axioms fixedVolumeCompletedMain_dim_two
end ShellCanonicalIso
