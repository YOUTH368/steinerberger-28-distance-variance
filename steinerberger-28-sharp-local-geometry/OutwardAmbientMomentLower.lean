/- SPDX-License-Identifier: MIT -/
import OutwardAmbientTransport
import ConvexWeightedMomentDefect
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal

namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact weighted symmetric-difference integral equals the actual normalized
second moment defect times the unit-ball volume, under equal volumes. -/
theorem weighted_symmdiff_eq_normalized_defect (K : Set E) (hK : MeasurableSet K)
    (hb : Bornology.IsBounded K) (hV : (volume : Measure E) (closedBall (0:E) 1) =
      (volume : Measure E) K) :
    let B := closedBall (0:E) 1
    (∫ x:E in (K\B)∪(B\K), |‖x‖^2-1|) =
      (volume : Measure E).real B *
        ((∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K)-
          (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume B)) := by
  dsimp only
  let B := closedBall (0:E) 1
  let μ := (volume : Measure E)
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hKfin : μ K≠∞ := hV.symm.trans_ne hBfin
  have hBV : 0<μ.real B :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' hBfin
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:E)
  have hiK : IntegrableOn (fun x:E => ‖x‖^2) K μ := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall K hK 0 R hR hKfin
  have hiB : IntegrableOn (fun x:E => ‖x‖^2) B μ := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall B hB 0 1 Subset.rfl hBfin
  have hI0 : μ (B\K)≠∞ := measure_ne_top_of_subset sdiff_subset hBfin
  have hO0 : μ (K\B)≠∞ := measure_ne_top_of_subset sdiff_subset hKfin
  have hI : IntegrableOn (fun x:E => ‖x‖^2-1) (B\K) μ :=
    (hiB.mono_set sdiff_subset).sub (integrableOn_const hI0)
  have hO : IntegrableOn (fun x:E => ‖x‖^2-1) (K\B) μ :=
    (hiK.mono_set sdiff_subset).sub (integrableOn_const hO0)
  have hEqI : (∫ x:E in B\K, |‖x‖^2-1|) = ∫ x:E in B\K, 1-‖x‖^2 := by
    apply setIntegral_congr_fun (hB.diff hK)
    intro x hx
    have hn : ‖x‖≤1 := by simpa only [B,mem_closedBall,dist_zero_right] using hx.1
    have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
    change |‖x‖^2-1|=1-‖x‖^2
    rw [abs_of_nonpos (by linarith : ‖x‖^2-1≤0)]
    ring
  have hEqO : (∫ x:E in K\B, |‖x‖^2-1|) = ∫ x:E in K\B, ‖x‖^2-1 := by
    apply setIntegral_congr_fun (hK.diff hB)
    intro x hx
    have hn : 1<‖x‖ := by simpa only [B,mem_closedBall,dist_zero_right,not_le] using hx.2
    have hh := pow_le_pow_left₀ zero_le_one hn.le 2
    change |‖x‖^2-1|=‖x‖^2-1
    rw [abs_of_nonneg (by linarith : 0≤‖x‖^2-1)]
  have hdis : Disjoint (K\B) (B\K) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hx.2 hy.1
  change (∫ x:E in (K\B)∪(B\K), |‖x‖^2-1|) = μ.real B * _
  rw [setIntegral_union hdis (hB.diff hK) hO.abs hI.abs,hEqI,hEqO,
    ConvexDistancePolar.normalized_moment_defect_eq_weighted K hK hb hV]
  change _ = μ.real B*((((∫ x:E in B\K, 1-‖x‖^2)+(∫ x:E in K\B, ‖x‖^2-1)))/μ.real B)
  field_simp
  ring

/-- Actual ambient outward apex moment lower bound via an existential
orthogonal product representation, retaining the integrated top profile.
This is not yet the final angular calibration/exact asymptotic coefficient. -/
theorem ambient_moment_defect_ge_top_profile (K : Set E) (hc : IsCompact K)
    (hcv : Convex ℝ K) (hd : 2≤Module.finrank ℝ E)
    (hV : (volume : Measure E) (closedBall (0:E) 1)=(volume : Measure E) K)
    (e:E) (he : ‖e‖=1) {h T:ℝ} (hh : 0<h) (hh1 : h≤1/2)
    (hsafe : h*T^2<(1-h)^2) (herr : h*(1+2*T^2)≤1/2)
    (hinner : closedBall (0:E) (1-h) ⊆ K)
    (houter : K⊆closedBall (0:E) (1+h))
    (hapex : (1+h) • e∈K) :
    let L : Submodule ℝ E := ℝ ∙ e
    ∃ Kp : Set (ℝ × Lᗮ),
      IsCompact Kp ∧ Convex ℝ Kp ∧ ballSquared (1-h)⊆Kp ∧ Kp⊆ballSquared (1+h) ∧
      (1+h,0)∈Kp ∧
      h^2*(∫ y : Lᗮ in closedBall 0 (Real.sqrt h*T),
        (((top Kp y-1)/h)+‖y‖^2/(2*h))^2-6*h*(1+2*T^2)^3) ≤
      (volume : Measure E).real (closedBall (0:E) 1) *
        ((∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K)-
          (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume (closedBall (0:E) 1))) := by
  dsimp only
  let L : Submodule ℝ E := ℝ ∙ e
  obtain ⟨Kp,hcP,hcvP,hiP,hoP,hapP,hEq⟩ :=
    ambient_apex_transport K hc hcv e he hh hh1 hinner houter hapex
  have he0 : e≠0 := by intro h; simp [h] at he
  have hdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hperp : 0<Module.finrank ℝ Lᗮ := by
    have := L.finrank_add_finrank_orthogonal
    omega
  let _ : Nontrivial Lᗮ := Module.nontrivial_of_finrank_pos hperp
  obtain ⟨θ,heθ⟩ := exists_norm_eq (E:=Lᗮ) (show (0:ℝ)≤1 by norm_num)
  have hlow := product_defect_ge_horizontal_profile Kp hcP hcvP hh hh1 hsafe herr hiP hoP hapP θ heθ
  rw [←hEq] at hlow
  rw [weighted_symmdiff_eq_normalized_defect K hc.isClosed.measurableSet hc.isBounded hV] at hlow
  exact ⟨Kp,hcP,hcvP,hiP,hoP,hapP,hlow⟩

end OutwardTopGraph
#print axioms OutwardTopGraph.weighted_symmdiff_eq_normalized_defect
#print axioms OutwardTopGraph.ambient_moment_defect_ge_top_profile
