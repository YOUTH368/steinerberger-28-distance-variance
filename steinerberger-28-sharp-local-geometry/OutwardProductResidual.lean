/- SPDX-License-Identifier: MIT -/
import OutwardAngularResidual
import OutwardHorizontalEnergy
import OutwardProductDefectLower
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The real product weighted symmetric difference controls the actual
Haar L² residual after subtraction of the sharp leading moment and
an explicit O(h) local error. -/
theorem actual_product_residual_lower
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    (hm:0<Module.finrank ℝ E)
    {h T:ℝ} (hh:0<h) (hh1:h≤1/2) (hT:0<T)
    (hsafe:h*T^2<(1-h)^2) (herr:h*(1+2*T^2)≤1/2)
    (hcal:T^2/2=ConeCalibration.b (Module.finrank ℝ E:ℝ))
    (hinner:ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    (hapex:(1+h,(0:E))∈K) :
    h^(((Module.finrank ℝ E:ℝ)+4)/2)*
      ((volume:Measure E).real (closedBall (0:E) 1)*
        (8*T^(Module.finrank ℝ E)/(((Module.finrank ℝ E:ℝ)+1)^2*
          ((Module.finrank ℝ E:ℝ)+2)*((Module.finrank ℝ E:ℝ)+4))) +
        (∫ x:E in closedBall 0 T,normalizedTopResidual K h T x)-
        (6*h*(1+2*T^2)^3)*T^(Module.finrank ℝ E)*(volume:Measure E).real (closedBall (0:E) 1)) ≤
      ∫ x:ℝ×E in (K\ballSquared 1)∪(ballSquared 1\K),
        |x.1^2+‖x.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure E)) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hm
  obtain ⟨θ,hθ⟩ := exists_norm_eq (E:=E) (show (0:ℝ)≤1 by norm_num)
  have hP := product_defect_ge_horizontal_profile K hc hcv hh hh1 hsafe herr hinner houter hapex θ hθ
  rw [horizontal_energy_dilation K hc hcv hh hh1 hT.le hsafe hinner] at hP
  have hA := actual_angular_top_energy_residual_lower K hc hcv hm hh hh1 hT hsafe hcal hinner houter hapex
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hA _) (Real.rpow_nonneg hh.le _)).trans hP

end OutwardTopGraph
#print axioms OutwardTopGraph.actual_product_residual_lower
