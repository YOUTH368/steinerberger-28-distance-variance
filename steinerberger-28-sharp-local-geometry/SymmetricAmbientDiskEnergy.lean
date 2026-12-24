/- SPDX-License-Identifier: MIT -/
import OutwardAmbientDiskEnergy
import SymmetricProductHalfDefect
import SymmetricApexLocalization
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal
namespace OutwardTopGraph
open ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An arbitrary fixed transverse disk's actual top energy of a symmetric
body is controlled by HALF its total weighted symmetric difference,
with explicit O(h) error. -/
theorem actual_symmetric_axis_disk_energy_upper
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K) (hd:2≤Module.finrank ℝ E)
    (hsym:∀ x∈K,-x∈K)
    (hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K)
    (e:E) (he:‖e‖=1) {h R:ℝ} (hh:0<h) (hh1:h≤1/2) (hR:0<R)
    (hsafe:h*R^2<(1-h)^2) (herr:h*(1+2*R^2)≤1/2)
    (hinner:closedBall (0:E) (1-h)⊆K) (houter:K⊆closedBall (0:E) (1+h))
    (hapex:(1+h)•e∈K) :
    2*(axisTopDiskEnergy K e he h R-h*diskEnergyError e R)≤
      ((∫ x:E,‖x‖^2 ∂normalizedVolume K)-
        (∫ x:E,‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1)))/
      h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let L : Submodule ℝ E := ℝ∙e
  let d : ℝ := Module.finrank ℝ E
  let m := Module.finrank ℝ Lᗮ
  let A := (volume:Measure E).real (closedBall (0:E) 1)
  let W := (volume:Measure Lᗮ).real (closedBall 0 1)
  let Kp := axisProductBody K e he
  let I := ∫ x:Lᗮ in closedBall 0 R,normalizedTopEnergy Kp h x
  let G := (∫ x:E,‖x‖^2 ∂normalizedVolume K)-
    (∫ x:E,‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1))
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hadd : m+1=Module.finrank ℝ E := by
    have H := L.finrank_add_finrank_orthogonal
    dsimp [m]
    omega
  have hmn : m=Module.finrank ℝ E-1 := by omega
  have hm : 0<m := by omega
  have hm4 : (m:ℝ)+4=d+3 := by
    have hmc : (m:ℝ)+1=d := by dsimp [d]; exact_mod_cast hadd
    linarith
  let _ : Nontrivial Lᗮ := Module.nontrivial_of_finrank_pos hm
  obtain ⟨θ,hθ⟩ := exists_norm_eq (E:=Lᗮ) (show (0:ℝ)≤1 by norm_num)
  obtain ⟨hF,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  obtain ⟨hcP,hcvP,hiP,hoP,hapP,hEq⟩ := ambient_apex_transport_of_coordinates K hc hcv e
    (canonicalAxisCoordinates e he) hF hFe hN hh hh1 hinner houter hapex
  have hsymP : ∀ p∈Kp,-p∈Kp := by
    rintro p ⟨x,hx,rfl⟩
    refine ⟨-x,hsym x hx,?_⟩
    exact map_neg _ _
  let S := ((Kp\ballSquared 1)∪(ballSquared 1\Kp))∩{p:ℝ×Lᗮ|0<p.1}
  have hB : MeasurableSet (ballSquared (E:=Lᗮ) 1) :=
    (compact_ballSquared 1 zero_le_one).isClosed.measurableSet
  have hSm : MeasurableSet S :=
    ((hcP.isClosed.measurableSet.diff hB).union (hB.diff hcP.isClosed.measurableSet)).inter
      (measurableSet_lt measurable_const measurable_fst)
  have hRaw := product_localized_defect_ge_horizontal_profile Kp hcP hcvP hh hh1 hsafe herr hiP hoP hapP θ hθ
    S hSm inter_subset_left (fun y hy t ht=>vertical_segment_in_positive_diff Kp hcP hcvP hh hh1 hsafe hiP hoP hy ht)
  rw [horizontal_energy_dilation Kp hcP hcvP hh hh1 hR.le hsafe hiP] at hRaw
  have hHalf := symmetric_product_positive_half_budget Kp hcP hsymP hh hh1 hoP
  have hRaw₂ := (mul_le_mul_of_nonneg_left hRaw (by norm_num : 0≤(2:ℝ))).trans hHalf
  change (∫ x:E in (K\closedBall 0 1)∪(closedBall 0 1\K),|‖x‖^2-1|)=
    ∫ x:ℝ×Lᗮ in (Kp\ballSquared 1)∪(ballSquared 1\Kp),|x.1^2+‖x.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure Lᗮ)) at hEq
  rw [←hEq,weighted_symmdiff_eq_normalized_defect K hc.isClosed.measurableSet hc.isBounded hV] at hRaw₂
  change 2*(h^(((m:ℝ)+4)/2)*(I-(6*h*(1+2*R^2)^3)*R^m*W))≤A*G at hRaw₂
  rw [hm4] at hRaw₂
  let P := h^((d+3)/2)
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  change 2*(I/A-h*(6*(1+2*R^2)^3*R^(Module.finrank ℝ E-1)*(W/A)))≤G/P
  rw [←hmn]
  apply (le_div_iff₀ hP).2
  apply le_of_mul_le_mul_left _ hA
  have heq : A*(2*(I/A-h*(6*(1+2*R^2)^3*R^m*(W/A)))*P)=2*(P*(I-(6*h*(1+2*R^2)^3)*R^m*W)) := by
    field_simp
  rw [heq]
  exact hRaw₂


end OutwardTopGraph
#print axioms OutwardTopGraph.actual_symmetric_axis_disk_energy_upper
