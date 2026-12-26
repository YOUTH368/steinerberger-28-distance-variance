/- SPDX-License-Identifier: MIT -/
import CanonicalIsometry

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Exact extended pair-distance variance under positive dilation. The
ENNReal factor also handles genuinely infinite variance without truncation. -/
theorem pairExtendedVariance_map_dilate (μ : Measure E) [SFinite μ]
    {s : ℝ} (hs : 0 < s) :
    pairExtendedVariance (μ.map (fun x : E => s • x)) =
      ENNReal.ofReal (s^2) * pairExtendedVariance μ := by
  let T : E ≃ᵐ E := MeasurableEquiv.smul₀ s hs.ne'
  let G : E × E ≃ᵐ E × E := T.prodCongr T
  let f (p : E × E) := ‖p.1-p.2‖
  have he : (μ.map (fun x : E => s • x)).prod (μ.map (fun x : E => s • x)) =
      (μ.prod μ).map G := Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)
  have hnorm (p : E × E) : f (G p) = s * f p := by
    change ‖s • p.1 - s • p.2‖ = s * ‖p.1-p.2‖
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hmap : evariance f ((μ.prod μ).map G) = evariance (fun p => f (G p)) (μ.prod μ) := by
    unfold evariance
    rw [integral_map_equiv, lintegral_map_equiv]
  change evariance f ((μ.map _).prod (μ.map _)) = ENNReal.ofReal (s^2) * evariance f (μ.prod μ)
  rw [he, hmap]
  simp_rw [hnorm]
  exact evariance_mul s f (μ.prod μ)

/-- The actual image of a set under dilation by positive s, written with its
inverse map so no measurability of images needs to be assumed. -/
def dilatedSet (s : ℝ) (S : Set E) : Set E := (fun x : E => s⁻¹ • x) ⁻¹' S

def dilationMass (s : ℝ) (v : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (s^(Module.finrank ℝ E)) * v

/-- Physical Lebesgue volume scales by s^d. This uses the exact Haar map
normalization, not an unspecified proportionality constant. -/
theorem volume_dilatedSet {s : ℝ} (hs : 0 < s) (S : Set E) :
    (volume : Measure E) (dilatedSet s S) = dilationMass (E:=E) s ((volume : Measure E) S) := by
  unfold dilatedSet dilationMass
  rw [Measure.addHaar_preimage_smul (volume : Measure E) (inv_ne_zero hs.ne'),
    inv_pow, inv_inv, abs_of_pos (pow_pos hs _)]

/-- The fixed-volume law pushes forward under dilation into precisely the
normalized uniform law at the scaled physical volume. -/
theorem fixedUniform_dilate {s : ℝ} (hs : 0 < s) (v : ℝ≥0∞)
    (hv : v ≠ 0) (hvt : v ≠ ∞) (S : Set E) :
    (fixedUniform v S).map (fun x : E => s • x) =
      fixedUniform (dilationMass (E:=E) s v) (dilatedSet s S) := by
  let T : E ≃ᵐ E := MeasurableEquiv.smul₀ s hs.ne'
  have hT : (T : E → E) = fun x : E => s • x := rfl
  have hpre : T ⁻¹' dilatedSet s S = S := by
    ext x
    change s⁻¹ • (s • x) ∈ S ↔ x ∈ S
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [← hT]
  unfold fixedUniform
  calc
    _ = ((v⁻¹ • (volume : Measure E)).restrict (T ⁻¹' dilatedSet s S)).map T := by rw [hpre]
    _ = _ := by
      rw [← T.measurableEmbedding.restrict_map, Measure.map_smul, hT,
        Measure.map_addHaar_smul volume hs.ne', abs_of_pos (inv_pos.mpr (pow_pos hs _)),
        ENNReal.ofReal_inv_of_pos (pow_pos hs _), smul_smul]
      unfold dilationMass
      rw [ENNReal.mul_inv (Or.inr hvt) (Or.inr hv), mul_comm]

/-- The actual extended objective scales exactly for every measurable region
of prescribed positive finite volume, with no moment bound on the region. -/
theorem fixedValue_dilate {s : ℝ} (hs : 0 < s) (v : ℝ≥0∞)
    (hv : v ≠ 0) (hvt : v ≠ ∞) (S : Set E) (hvol : (volume : Measure E) S = v) :
    pairExtendedVariance (fixedUniform (dilationMass (E:=E) s v) (dilatedSet s S)) =
      ENNReal.ofReal (s^2) * pairExtendedVariance (fixedUniform v S) := by
  let _ := fixedUniform_probability v hv hvt S hvol
  rw [← fixedUniform_dilate hs v hv hvt S, pairExtendedVariance_map_dilate _ hs]

end ShellCanonicalIso
#print axioms ShellCanonicalIso.pairExtendedVariance_map_dilate
#print axioms ShellCanonicalIso.volume_dilatedSet
#print axioms ShellCanonicalIso.fixedUniform_dilate
#print axioms ShellCanonicalIso.fixedValue_dilate
