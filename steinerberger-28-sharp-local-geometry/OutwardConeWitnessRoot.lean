/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology

namespace OutwardTopGraph

/-- Larger intersection root divided by sqrt(h). -/
def coneRootScaled (c h:ℝ) : ℝ :=
  ((1+h)*c + Real.sqrt (c^2-2-h))/(1+c^2*h)
def coneRootRadius (c h:ℝ) : ℝ := Real.sqrt h * coneRootScaled c h
def coneSlope (c h:ℝ) : ℝ := c*Real.sqrt h
def coneJoinHeight (c h:ℝ) : ℝ := 1+h-coneSlope c h*coneRootRadius c h

/-- Exact quadratic larger-root equation and slope gap. -/
theorem cone_root_equations {c h:ℝ} (hh:0≤h) (hc:c^2-2-h≥0) :
    let R := coneRootRadius c h
    let S := coneJoinHeight c h
    R^2+S^2=1 ∧
      coneRootScaled c h-c*S=Real.sqrt (c^2-2-h) := by
  dsimp only
  let β := Real.sqrt (c^2-2-h)
  let X := coneRootScaled c h
  have hden : 0<1+c^2*h := by positivity
  have hb : β^2=c^2-2-h := Real.sq_sqrt hc
  have hX : (1+c^2*h)*X=(1+h)*c+β := by
    unfold X coneRootScaled β
    field_simp
  have hQ : (1+c^2*h)*X^2-2*(1+h)*c*X+(2+h)=0 := by
    have hsq := congrArg (fun x:ℝ => x^2) hX
    have hlinear := congrArg (fun x:ℝ => 2*(1+h)*c*x) hX
    have hr : (1+c^2*h)*((1+c^2*h)*X^2-2*(1+h)*c*X+(2+h))=0 := by
      nlinarith only [hsq,hlinear,hb]
    exact (mul_eq_zero.mp hr).resolve_left hden.ne'
  have hR2 : (coneRootRadius c h)^2=h*X^2 := by
    unfold coneRootRadius
    rw [mul_pow,Real.sq_sqrt hh]
  have hS : coneJoinHeight c h=1+h-c*h*X := by
    unfold coneJoinHeight coneSlope coneRootRadius X
    rw [show c*Real.sqrt h*(Real.sqrt h*coneRootScaled c h) =
      c*(Real.sqrt h)^2*coneRootScaled c h by ring,Real.sq_sqrt hh]
  rw [hR2,hS]
  constructor
  · nlinarith only [congrArg (fun x:ℝ => h*x) hQ]
  · change X-c*(1+h-c*h*X)=β
    linarith only [hX]

theorem cone_root_scaled_tendsto (c:ℝ) :
    Tendsto (coneRootScaled c) (𝓝 0) (𝓝 (c+Real.sqrt (c^2-2))) := by
  have hf : Continuous (fun h:ℝ => (1+h)*c+Real.sqrt (c^2-2-h)) := by fun_prop
  have hg : Continuous (fun h:ℝ => 1+c^2*h) := by fun_prop
  have h := hf.continuousAt.div (hg.continuousAt (x:=0)) (by norm_num)
  change Tendsto (fun h:ℝ => ((1+h)*c+Real.sqrt (c^2-2-h))/(1+c^2*h)) _ _
  simpa [ContinuousAt,Pi.div_def] using h

theorem cone_radius_tendsto (c:ℝ) :
    Tendsto (coneRootRadius c) (𝓝 0) (𝓝 0) := by
  have hs : Tendsto (fun h:ℝ => Real.sqrt h) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using Real.continuous_sqrt.continuousAt (x:=0)
  change Tendsto (fun h:ℝ=>Real.sqrt h*coneRootScaled c h) _ _
  simpa using hs.mul (cone_root_scaled_tendsto c)

theorem cone_slope_tendsto (c:ℝ) : Tendsto (coneSlope c) (𝓝 0) (𝓝 0) := by
  have hs : Tendsto (fun h:ℝ => Real.sqrt h) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using Real.continuous_sqrt.continuousAt (x:=0)
  change Tendsto (fun h:ℝ=>c*Real.sqrt h) _ _
  simpa using hs.const_mul c

theorem cone_join_tendsto (c:ℝ) : Tendsto (coneJoinHeight c) (𝓝 0) (𝓝 1) := by
  have h := ((tendsto_const_nhds (x:=1)).add tendsto_id).sub
    ((cone_slope_tendsto c).mul (cone_radius_tendsto c))
  change Tendsto (fun h:ℝ=>1+h-coneSlope c h*coneRootRadius c h) _ _
  simpa using h

/-- The actual cone root and tangent parameters satisfy all geometric
admissibility conditions for all sufficiently small positive h. -/
theorem eventually_cone_parameters {c:ℝ} (hc:0<c) (hc2:2<c^2) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      let R := coneRootRadius c h
      let S := coneJoinHeight c h
      let q := coneSlope c h
      0<R ∧ R<1 ∧ 0<S ∧ S^2+R^2=1 ∧
      0≤q ∧ q≤1+h ∧ 1+h-q*R=S ∧ q≤R/S := by
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0,h∈Ioi 0 := self_mem_nhdsWithin
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0,h<c^2-2 :=
    (eventually_lt_nhds (by linarith : 0<c^2-2)).filter_mono nhdsWithin_le_nhds
  have hR : ∀ᶠ h : ℝ in 𝓝[>] 0,coneRootRadius c h<1 :=
    ((cone_radius_tendsto c).mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
  have hS : ∀ᶠ h : ℝ in 𝓝[>] 0,0<coneJoinHeight c h :=
    ((cone_join_tendsto c).mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds zero_lt_one)
  have hq : ∀ᶠ h : ℝ in 𝓝[>] 0,coneSlope c h<1 :=
    ((cone_slope_tendsto c).mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hp,hsmall,hR,hS,hq] with h hhp hhs hR' hS' hq'
  dsimp only
  have hh : 0<h := hhp
  have hhA : 0≤c^2-2-h := by linarith
  obtain ⟨hunit,hgap⟩ := cone_root_equations hh.le hhA
  have hRpos : 0<coneRootRadius c h := by
    unfold coneRootRadius coneRootScaled
    positivity
  have hq0 : 0≤coneSlope c h := by unfold coneSlope; positivity
  have hslope : coneSlope c h≤coneRootRadius c h/coneJoinHeight c h := by
    apply (le_div_iff₀ hS').2
    unfold coneSlope coneRootRadius
    have hgap' : c*coneJoinHeight c h≤coneRootScaled c h := by
      linarith [Real.sqrt_nonneg (c^2-2-h)]
    nlinarith only [mul_le_mul_of_nonneg_right hgap' (Real.sqrt_nonneg h)]
  exact ⟨hRpos,hR',hS',by linarith only [hunit],hq0,by linarith,rfl,hslope⟩

/-- At the calibrated slope c=(1+U²/2)/U the larger root tends to U. -/
theorem calibrated_root_limit {U:ℝ} (hU:0<U) (hU2:2<U^2) :
    let c := (1+U^2/2)/U
    Tendsto (coneRootScaled c) (𝓝 0) (𝓝 U) := by
  dsimp only
  let c := (1+U^2/2)/U
  have hUc : U*c=1+U^2/2 := by unfold c; field_simp
  have hdiff : 0<U-c := by
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos hU.le hn
    rw [mul_sub,hUc,←pow_two] at hm
    linarith
  have hsq : (U-c)^2=c^2-2 := by nlinarith only [hUc]
  have hroot : c+Real.sqrt (c^2-2)=U := by
    rw [←hsq,Real.sqrt_sq hdiff.le]
    ring
  change Tendsto (coneRootScaled c) _ _
  exact hroot ▸ cone_root_scaled_tendsto c

end OutwardTopGraph
#print axioms OutwardTopGraph.cone_root_equations
#print axioms OutwardTopGraph.eventually_cone_parameters
#print axioms OutwardTopGraph.calibrated_root_limit
