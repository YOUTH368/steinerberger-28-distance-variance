/- SPDX-License-Identifier: MIT -/
import SharpVarianceLocalNative
import SharpBallPotentialDerivative
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.MetricSpace.HausdorffDistance
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- For an actual nonempty bounded closed convex K, sufficiently small
Hausdorff distance to the unit ball forces its entire symmetric
difference into the corresponding thin radial annulus. -/
theorem convex_hausdorff_symmetricDifference_annulus (K : Set E)
    (hK : IsClosed K) (hcv : Convex ℝ K) (hb : Bornology.IsBounded K) (hne : K.Nonempty)
    {δ : ℝ} (hH : hausdorffDist K (closedBall (0:E) 1)<δ) :
    (∀ x∈K\closedBall (0:E) 1, |‖x‖-1|<δ) ∧
    (∀ x∈closedBall (0:E) 1\K, |‖x‖-1|<δ) := by
  let B := closedBall (0:E) 1
  have hBne : B.Nonempty := ⟨0,by simp [B]⟩
  have hBbd : Bornology.IsBounded B := isBounded_closedBall
  have hf := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne hBne hb hBbd
  have hH' : hausdorffDist B K<δ := by
    rw [hausdorffDist_comm]; exact hH
  have hf' := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hBne hne hBbd hb
  constructor
  · intro x hx
    have hxK : x∈K := hx.1
    have hxB : x∉B := hx.2
    have hxN : 1<‖x‖ := by
      simpa only [B,dist_zero_right] using lt_of_not_ge (fun hh => hxB (mem_closedBall.mpr hh))
    obtain ⟨z,hz,hxz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hxK hH hf
    have hzN : ‖z‖≤1 := by simpa only [dist_zero_right] using mem_closedBall.mp hz
    have hN : ‖x‖≤‖x-z‖+‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x-z) z
    rw [dist_eq_norm] at hxz
    rw [abs_of_pos (sub_pos.mpr hxN)]
    linarith
  · intro x hx
    have hxB : x∈B := hx.1
    have hxK : x∉K := hx.2
    have hxN : ‖x‖≤1 := by simpa only [dist_zero_right] using mem_closedBall.mp hxB
    obtain ⟨f,u,hlt,hux⟩ := geometric_hahn_banach_closed_point hcv hK hxK
    let w := (InnerProductSpace.toDual ℝ E).symm f
    have hdual (z : E) : ⟪w,z⟫=f z := InnerProductSpace.toDual_symm_apply
    have hw0 : w≠0 := by
      intro hw
      obtain ⟨z,hz⟩ := hne
      have hh := hlt z hz
      rw [← hdual z,hw,inner_zero_left] at hh
      rw [← hdual x,hw,inner_zero_left] at hux
      linarith
    have hwpos : 0<‖w‖ := norm_pos_iff.mpr hw0
    let e := ‖w‖⁻¹ • w
    have heN : ‖e‖=1 := by
      unfold e
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hwpos.le),inv_mul_cancel₀ hwpos.ne']
    have heinner (z : E) : ⟪e,z⟫ = ‖w‖⁻¹*f z := by
      unfold e
      rw [real_inner_smul_left,hdual]
    have hsep (z : E) (hz : z∈K) : ⟪e,z⟫<‖x‖ := by
      rw [heinner]
      calc
        _ < ‖w‖⁻¹*f x := mul_lt_mul_of_pos_left ((hlt z hz).trans hux) (inv_pos.mpr hwpos)
        _ = ⟪e,x⟫ := (heinner x).symm
        _ ≤ ‖e‖*‖x‖ := real_inner_le_norm _ _
        _ = ‖x‖ := by rw [heN,one_mul]
    have heB : e∈B := by simp [B,dist_zero_right,heN]
    obtain ⟨z,hz,hez⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt heB hH' hf'
    have hIp := real_inner_le_norm e (e-z)
    rw [inner_sub_right,real_inner_self_eq_norm_sq,heN,one_pow,one_mul] at hIp
    rw [dist_eq_norm] at hez
    have hh := hsep z hz
    rw [abs_of_nonpos (sub_nonpos.mpr hxN)]
    linarith

/-- Actual local variance estimate triggered by the actual Hausdorff distance.
The coefficient is the explicit derivative integral of the true ball
distance potential. No derivative existence or regularity hypothesis remains.
The closed numerical evaluation of this integral is a separate task. -/
theorem actual_convex_variance_local_hausdorff_lower
    (hd : 2≤Module.finrank ℝ E) (e : E) (he : ‖e‖=1)
    {ε : ℝ} (hε : 0<ε) :
    let l := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb : Measure E)
    ∃ δ : ℝ, 0<δ ∧ ∀ K : Set E, IsClosed K → Convex ℝ K →
      Bornology.IsBounded K →
      (volume : Measure E) K=(volume : Measure E) (closedBall (0:E) 1) →
      (∫ x : E, x ∂normalizedVolume K)=0 →
      hausdorffDist K (closedBall (0:E) 1)<δ →
      let α := normalizedVolume K
      let β := (unitBallProb : Measure E)
      let Mα := VarianceCut.innerSpaceMean α α
      let Mβ := VarianceCut.innerSpaceMean β β
      let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
      0≤G ∧ Mα-Mβ≤(l+2*ε)*G ∧
      (VarianceCut.pairDistanceVariance α)-(VarianceCut.pairDistanceVariance β) ≥
        (2-2*Mβ*(l+2*ε)-(l+2*ε)^2*G)*G := by
  dsimp only
  let l := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb : Measure E)
  have hl : 0≤l := actual_unitBall_radial_derivative_nonneg e he
  have hDer := actual_unitBall_radial_hasDerivAt hd e he
  obtain ⟨δ,hδ,hLocal⟩ := actual_variance_local_radial_derivative_lower e he hl hε hDer
  refine ⟨δ,hδ,?_⟩
  intro K hK hcv hb hV hc hH
  have hne : K.Nonempty := by
    by_contra! hEmpty
    rw [hEmpty,measure_empty] at hV
    exact (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne' hV.symm
  obtain ⟨hOut,hIn⟩ := convex_hausdorff_symmetricDifference_annulus K hK hcv hb hne hH
  exact hLocal K hK.measurableSet hb hV hc hOut hIn

#print axioms convex_hausdorff_symmetricDifference_annulus
#print axioms actual_convex_variance_local_hausdorff_lower
end ConvexDistancePolar
