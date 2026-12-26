/- SPDX-License-Identifier: MIT -/
import CanonicalShapeValue
import CanonicalDilation
set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dilatedSet_squaredShell {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    dilatedSet s (squaredShell (E:=E) a b) = squaredShell (s^2*a) (s^2*b) := by
  ext x
  change (a ≤ ‖s⁻¹ • x‖^2 ∧ ‖s⁻¹ • x‖^2 ≤ b) ↔
    (s^2*a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ s^2*b)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow]
  rw [show (s^2)⁻¹ * ‖x‖^2 = ‖x‖^2 / s^2 by rw [div_eq_mul_inv,mul_comm]]
  rw [le_div_iff₀ (sq_pos_of_pos hs), div_le_iff₀ (sq_pos_of_pos hs), mul_comm a (s^2), mul_comm b (s^2)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dilatedSet_inv_preimage {s : ℝ} (hs : 0 < s) (S : Set E) :
    dilatedSet s ((fun x : E => s • x) ⁻¹' S) = S := by
  ext x
  change s • (s⁻¹ • x) ∈ S ↔ x ∈ S
  rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]

/-- For the actual fixed-volume variance, both the minimum and the full
translation orbit of optimizers at volume v transport by positive
dilation. The output identifies the scaled squared radii, not just the
optimal value. The canonical shape hypothesis is required only at v. -/
theorem canonicalShapeAt_scaled (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    {s : ℝ} (hs : 0 < s) (h : CanonicalShapeAt (E:=E) v) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ (a=0 ↔ Module.finrank ℝ E≤4) ∧
      fixedCompetitor v (squaredShell (E:=E) a b) ∧
      let w := dilationMass (E:=E) s v
      let B := squaredShell (E:=E) (s^2*a) (s^2*b)
      fixedCompetitor w B ∧
      pairExtendedVariance (fixedUniform w B) =
        ENNReal.ofReal (s^2) * pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) ∧
      (∀ T : Set E, MeasurableSet T → (volume : Measure E) T=w →
        pairExtendedVariance (fixedUniform w B) ≤ pairExtendedVariance (fixedUniform w T) ∧
        (pairExtendedVariance (fixedUniform w T) = pairExtendedVariance (fixedUniform w B) ↔
          ∃ z:E, T =ᵐ[(volume : Measure E)] (fun x : E=>x-z) ⁻¹' B)) ∧
      (∀ T : Set E, MeasurableSet T → (volume : Measure E) T=w →
        (5≤Module.finrank ℝ E) →
        pairExtendedVariance (fixedUniform w T) = pairExtendedVariance (fixedUniform w B) →
        ∀ K : Set E, Convex ℝ K → ¬(K =ᵐ[(volume : Measure E)] T)) := by
  obtain ⟨a,b,ha,hab,hd,hB,hfin,hmin,hnc⟩ := canonicalShapeAt_exact_value_iff v hv hvt h
  let A := squaredShell (E:=E) a b
  let B := squaredShell (E:=E) (s^2*a) (s^2*b)
  let w := dilationMass (E:=E) s v
  have hscale : dilatedSet s A = B := dilatedSet_squaredShell hs a b
  have hw : w≠0 := mul_ne_zero (by positivity) hv
  have hwt : w≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvt
  have hBV : (volume : Measure E) B=w := by rw [←hscale,volume_dilatedSet hs A,hB.2.1]
  have hBm : MeasurableSet B := squaredShell_measurable _ _
  have hBval : pairExtendedVariance (fixedUniform w B) =
      ENNReal.ofReal (s^2)*pairExtendedVariance (fixedUniform v A) := by
    rw [←hscale]
    exact fixedValue_dilate hs v hv hvt A hB.2.1
  have hBfin : pairExtendedVariance (fixedUniform w B) < ∞ := by
    rw [hBval]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  let _ := fixedUniform_probability w hw hwt B hBV
  have hm : AEStronglyMeasurable (fun p : E×E => ‖p.1-p.2‖)
      ((fixedUniform w B).prod (fixedUniform w B)) := by fun_prop
  have hBcomp : fixedCompetitor w B :=
    ⟨hBm,hBV,(memLp_two_iff_integrable_sq hm).mp ((evariance_lt_top_iff_memLp hm).mp hBfin)⟩
  have hfactor : ENNReal.ofReal (s^2) ≠ 0 := by positivity
  have hprevol (T : Set E) (hTv : (volume : Measure E) T=w) :
      (volume : Measure E) ((fun x : E=>s • x) ⁻¹' T)=v := by
    rw [Measure.addHaar_preimage_smul volume hs.ne',
      abs_of_pos (inv_pos.mpr (pow_pos hs _)),
      ENNReal.ofReal_inv_of_pos (pow_pos hs _),hTv]
    unfold w dilationMass
    rw [←mul_assoc,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]
  have hpreval (T : Set E) (hTv : (volume : Measure E) T=w) :
      pairExtendedVariance (fixedUniform w T) =
      ENNReal.ofReal (s^2)*pairExtendedVariance (fixedUniform v ((fun x : E=>s • x) ⁻¹' T)) := by
    have hh := fixedValue_dilate hs v hv hvt ((fun x : E=>s • x) ⁻¹' T) (hprevol T hTv)
    rw [dilatedSet_inv_preimage hs T] at hh
    exact hh
  have hoptpre (T : Set E) (hTm : MeasurableSet T) (hTv : (volume : Measure E) T=w)
      (he : pairExtendedVariance (fixedUniform w T)=pairExtendedVariance (fixedUniform w B)) :
      pairExtendedVariance (fixedUniform v ((fun x : E=>s • x) ⁻¹' T))=
        pairExtendedVariance (fixedUniform v A) := by
    rw [hpreval T hTv,hBval] at he
    exact (ENNReal.mul_right_inj hfactor ENNReal.ofReal_ne_top).mp he
  refine ⟨a,b,ha,hab,hd,hB,hBcomp,hBval,?_,?_⟩
  · intro T hTm hTv
    have hU := hmin _ (hTm.preimage (measurable_const_smul s)) (hprevol T hTv)
    refine ⟨?_,?_⟩
    · rw [hBval,hpreval T hTv]
      exact (ENNReal.mul_le_mul_iff_right hfactor ENNReal.ofReal_ne_top).mpr hU.1
    · constructor
      · intro he
        obtain ⟨z,hz⟩ := hU.2.mp (hoptpre T hTm hTv he)
        refine ⟨s • z,?_⟩
        have hh := (Measure.quasiMeasurePreserving_smul (volume : Measure E)
          (inv_ne_zero hs.ne')).tendsto_ae.eventually hz
        filter_upwards [hh] with x hx
        change (s • (s⁻¹ • x) ∈ T) = (s⁻¹ • x-z ∈ A) at hx
        change (x ∈ T) = (x-s • z ∈ B)
        rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul] at hx
        rw [←hscale]
        change (x ∈ T) = (s⁻¹ • (x-s • z) ∈ A)
        rw [smul_sub,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
        exact hx
      · rintro ⟨z,hz⟩
        exact translated_fixedValue w hw hwt T B hBV z hz
  · intro T hTm hTv hd' he K hK hKT
    let U := (fun x : E=>s • x) ⁻¹' T
    have hncU := hnc U (hTm.preimage (measurable_const_smul s))
      (hprevol T hTv) hd' (hoptpre T hTm hTv he)
    apply hncU ((fun x : E=>s • x) ⁻¹' K) (hK.linear_preimage (s • (LinearMap.id : E →ₗ[ℝ] E)))
    exact (Measure.quasiMeasurePreserving_smul (volume : Measure E) hs.ne').tendsto_ae.eventually hKT

#print axioms dilatedSet_squaredShell
#print axioms dilatedSet_inv_preimage
#print axioms canonicalShapeAt_scaled
end ShellCanonicalIso
