/- SPDX-License-Identifier: MIT -/
import GlobalInwardDepthLimit
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Radius of the largest centered ball in a set, defined as the real
supremum over all nonnegative radii (not artificially truncated). -/
def centeredInradius (C:Set E) : ℝ := sSup {r:ℝ | 0≤r ∧ closedBall (0:E) r⊆C}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ball_subset_from_unit_sphere (C:Set E) (hcv:Convex ℝ C) (h0:(0:E)∈C)
    {r:ℝ} (hr:0<r) (hSphere : ∀ f : E, ‖f‖ = 1 → (r • f) ∈ C) :
    closedBall (0:E) r⊆C := by
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  by_cases hx0 : x=0
  · simpa [hx0] using h0
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx0
  let f := ‖x‖⁻¹•x
  have hf : ‖f‖=1 := by
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  let q := ‖x‖/r
  have hq0 : 0≤q := div_nonneg (norm_nonneg _) hr.le
  have hq1 : q≤1 := (div_le_one hr).2 hx
  have H := hcv (hSphere f hf) h0 hq0 (sub_nonneg.mpr hq1) (by ring : q+(1-q)=1)
  rw [smul_zero,add_zero,smul_smul] at H
  have heq : q*r=‖x‖ := div_mul_cancel₀ _ hr.ne'
  rw [heq] at H
  unfold f at H
  rwa [smul_smul,mul_inv_cancel₀ hn.ne',one_smul] at H

/-- The actual centered inradius has the exact first-order inward debt
from the global radial-threshold conclusions. -/
theorem centered_inradius_depth_tendsto_of_thresholds
    (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hUpper:∀ τ:ℝ,dimensionNegativeDepth E<τ→τ≤1→
      ∀ᶠ i in l,∀ f:E,‖f‖=1→(1-τ*unitHausdorff (K i))•f∈closure (K i))
    (hLower:∀ τ:ℝ,0<τ→τ<dimensionNegativeDepth E→
      ∀ᶠ i in l,∃ f:E,‖f‖=1 ∧ (1-τ*unitHausdorff (K i))•f∉closure (K i)) :
    Tendsto (fun i=>(1-centeredInradius (closure (K i)))/unitHausdorff (K i)) l
      (𝓝 (dimensionNegativeDepth E)) := by
  let D := dimensionNegativeDepth E
  have hD0 : 0<D := dimension_negative_depth_positive hd
  have hD1 : D<1 := dimension_negative_depth_lt_one hd
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min (ε/2) (min (D/2) ((1-D)/2))
  have hδ : 0<δ := by unfold δ; positivity
  have hδε : δ≤ε/2 := min_le_left _ _
  have hδD : δ≤D/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ≤(1-D)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hLo : 0<D-δ := by linarith
  have hHi : D+δ≤1 := by linarith
  have hUp := hUpper (D+δ) (by linarith) hHi
  have hLow := hLower (D-δ) hLo (by linarith)
  filter_upwards [hAdm,hPos,hSmall,hUp,hLow] with i ha hp hs hu hl
  let h := unitHausdorff (K i)
  let C := closure (K i)
  let B : Set ℝ := {r:ℝ | 0≤r ∧ closedBall (0:E) r⊆C}
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
  have h0 : (0:E)∈C := hi (by rw [mem_closedBall,dist_self]; linarith)
  have hrhi : 0<1-(D+δ)*h := by nlinarith [mul_le_mul_of_nonneg_right hHi hp.le]
  have hrlo : 0<1-(D-δ)*h := by
    have hh : D-δ≤1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
  have hBall : closedBall (0:E) (1-(D+δ)*h)⊆C :=
    ball_subset_from_unit_sphere C hcv h0 hrhi hu
  have hn : 1-(D+δ)*h∈B := ⟨hrhi.le,hBall⟩
  obtain ⟨f,hf,hm⟩ := hl
  have hAll : ∀ r∈B, r≤1-(D-δ)*h := by
    intro r hr
    by_contra! hgt
    apply hm
    apply hr.2
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hrlo,hf,mul_one]
    exact hgt.le
  have hb : BddAbove B := ⟨_,hAll⟩
  have hCL : 1-(D+δ)*h≤sSup B := le_csSup hb hn
  have hCU : sSup B≤1-(D-δ)*h := csSup_le ⟨_,hn⟩ hAll
  have hRatLo : D-δ≤(1-sSup B)/h := by
    apply (le_div_iff₀ hp).2
    linarith
  have hRatHi : (1-sSup B)/h≤D+δ := by
    apply (div_le_iff₀ hp).2
    linarith
  rw [Real.dist_eq]
  change |(1-sSup B)/h-D|<ε
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Sharp asymptotic inward debt of the actual centered inradius in
the unrestricted convex class. -/
theorem asymptotic_optimal_centered_inradius_depth_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>(1-centeredInradius (closure (K i)))/unitHausdorff (K i)) l
      (𝓝 (dimensionNegativeDepth E)) := by
  obtain ⟨hUp,hLow⟩ := asymptotic_optimal_global_negative_depth_thresholds e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  exact centered_inradius_depth_tendsto_of_thresholds hd K hAdm hPos hH hUp hLow

/-- Sharp asymptotic debt of the actual centered inradius in the symmetric
class, with the same inward coefficient as the unrestricted class. -/
theorem symmetric_asymptotic_optimal_centered_inradius_depth_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>(1-centeredInradius (closure (K i)))/unitHausdorff (K i)) l
      (𝓝 (dimensionNegativeDepth E)) := by
  obtain ⟨hUp,hLow⟩ := symmetric_asymptotic_optimal_global_negative_depth_thresholds e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  exact centered_inradius_depth_tendsto_of_thresholds hd K hAdm hPos hH hUp hLow

#print axioms ball_subset_from_unit_sphere
#print axioms centered_inradius_depth_tendsto_of_thresholds
#print axioms asymptotic_optimal_centered_inradius_depth_limit
#print axioms symmetric_asymptotic_optimal_centered_inradius_depth_limit
end SharpMomentGeometry
