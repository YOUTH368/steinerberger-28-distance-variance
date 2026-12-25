/- SPDX-License-Identifier: MIT -/
import NegativeProjectedParametrization
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Global continuous formula for the inverse upper-hemisphere transverse
coordinate chart; it parametrizes unit rays only on the scaled disk. -/
def projectedRayChart (e:E) (he:‖e‖=1) (h:ℝ) (y:(ℝ∙e)ᗮ) : E :=
  (canonicalAxisCoordinates e he).symm (Real.sqrt (1-h*‖y‖^2),Real.sqrt h•y)

/-- Rescaled transverse coordinate of an arbitrary ambient vector. -/
def projectedRayProjection (e:E) (he:‖e‖=1) (h:ℝ) (f:E) : (ℝ∙e)ᗮ :=
  (Real.sqrt h)⁻¹•(canonicalAxisCoordinates e he f).2

/-- Inverse chart stays on the true upper unit hemisphere on the exact
scaled disk and projects precisely to the prescribed transverse point. -/
theorem projectedRayChart_is_unit (e:E) (he:‖e‖=1)
    {h:ℝ} (hh:0<h) (y:(ℝ∙e)ᗮ) (hy:h*‖y‖^2≤1) :
    ‖projectedRayChart e he h y‖=1 ∧
    0≤⟪projectedRayChart e he h y,e⟫_ℝ ∧
    projectedRayProjection e he h (projectedRayChart e he h y)=y := by
  let F := canonicalAxisCoordinates e he
  let a := Real.sqrt (1-h*‖y‖^2)
  let f := projectedRayChart e he h y
  have hFf : F f=(a,Real.sqrt h•y) := F.apply_symm_apply _
  obtain ⟨_,_,hN⟩ := canonicalAxisCoordinates_data e he
  have hn := hN f
  rw [hFf] at hn
  change a^2+‖Real.sqrt h•y‖^2=‖f‖^2 at hn
  have ha2 : a^2=1-h*‖y‖^2 := Real.sq_sqrt (sub_nonneg.mpr hy)
  have hY : ‖Real.sqrt h•y‖^2=h*‖y‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hh.le]
  have hf : ‖f‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (show (0:ℝ)≤1 by norm_num)).1
    linarith
  have hDot : 0≤⟪f,e⟫_ℝ := by
    rw [←canonicalAxisCoordinates_fst e he f]
    change 0≤(F f).1
    rw [hFf]
    exact Real.sqrt_nonneg _
  refine ⟨hf,hDot,?_⟩
  change (Real.sqrt h)⁻¹•(F f).2=y
  rw [hFf,smul_smul,inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hh),one_smul]

/-- Every upper unit hemisphere point has its transverse coordinate on
the closed scaled disk, and the chart is its exact inverse. -/
theorem projectedRayProjection_inverse (e:E) (he:‖e‖=1)
    {h:ℝ} (hh:0<h) (f:E) (hf:‖f‖=1) (hDot:0≤⟪f,e⟫_ℝ) :
    let y := projectedRayProjection e he h f
    h*‖y‖^2≤1 ∧ projectedRayChart e he h y=f := by
  dsimp only
  let F := canonicalAxisCoordinates e he
  let y := projectedRayProjection e he h f
  change h*‖y‖^2≤1 ∧ projectedRayChart e he h y=f
  have hs : 0<Real.sqrt h := Real.sqrt_pos.mpr hh
  have hs0 : Real.sqrt h≠0 := hs.ne'
  have hsy : Real.sqrt h•y=(F f).2 := by
    unfold y projectedRayProjection
    rw [smul_smul,mul_inv_cancel₀ hs0,one_smul]
  have hy : h*‖y‖^2=‖(F f).2‖^2 := by
    rw [←hsy,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.le,mul_pow,Real.sq_sqrt hh.le]
  obtain ⟨_,_,hN⟩ := canonicalAxisCoordinates_data e he
  have hn := hN f
  rw [hf] at hn
  have ha : 0≤(F f).1 := by
    change 0≤(canonicalAxisCoordinates e he f).1
    rwa [canonicalAxisCoordinates_fst]
  have hy1 : h*‖y‖^2≤1 := by
    rw [hy]
    nlinarith only [hn,sq_nonneg (F f).1]
  have haeq : Real.sqrt (1-h*‖y‖^2)=(F f).1 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) ha).1
    rw [Real.sq_sqrt (sub_nonneg.mpr hy1),hy]
    linarith only [hn]
  refine ⟨hy1,?_⟩
  apply F.injective
  change F (F.symm (Real.sqrt (1-h*‖y‖^2),Real.sqrt h•y))=F f
  rw [F.apply_symm_apply,haeq,hsy]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.projectedRayChart_is_unit
#print axioms SharpMomentGeometry.projectedRayProjection_inverse
