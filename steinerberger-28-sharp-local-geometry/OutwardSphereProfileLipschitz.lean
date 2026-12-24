/- SPDX-License-Identifier: MIT -/
import OutwardProfileLipschitz
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def normalizedSphereDeviation (K:Set (ℝ×E)) (h:ℝ) (x:E) : ℝ :=
  normalizedTopHeight K h x+‖x‖^2/2

def sphereProfileLipschitzBound (R:ℝ) : ℝ := 2*(1+2*(R+2)^2)+R

omit [MeasurableSpace E] [BorelSpace E] in
/-- Uniform Lipschitz estimate for deviation from the limiting sphere
paraboloid on any fixed normalized disk. -/
theorem normalizedSphereDeviation_lipschitz
    (K:Set (ℝ×E)) (hc:IsCompact K) (hcv:Convex ℝ K)
    (hm:0<Module.finrank ℝ E) {h R:ℝ}
    (hh:0<h) (hh1:h≤1/2) (hR:0<R) (hsafe:h*(R+2)^2<(1-h)^2)
    (hinner:ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    (hapex:(1+h,(0:E))∈K) :
    LipschitzOnWith (Real.toNNReal (sphereProfileLipschitzBound R))
      (normalizedSphereDeviation K h) (closedBall (0:E) R) := by
  let M := 1+2*(R+2)^2
  let B := closedBall (0:E) R
  let z := normalizedTopHeight K h
  have hcZ := normalizedTopHeight_concaveOn K hc hcv hh hh1 hsafe hinner
  have hcZ' : ConcaveOn ℝ (ball (0:E) (R+2)) z :=
    hcZ.subset ball_subset_closedBall (convex_ball _ _)
  have hbZ := normalizedTopHeight_abs_le K hc hcv hm hh hh1 hsafe hinner houter hapex
  have hBound (x:E) (hx:dist x 0<R+2) : |z x|≤M := hbZ x (ball_subset_closedBall hx)
  have hLipZ := hcZ'.lipschitzOnWith_of_abs_le (ε:=(1:ℝ)) (by norm_num) hBound
  have hZL : LipschitzOnWith (Real.toNNReal (2*M)) z B := by
    have hsub : B⊆ball (0:E) (R+2-1) := by
      intro x hx
      change dist x 0<R+2-1
      have hh := mem_closedBall.mp hx
      linarith
    simpa only [div_one] using hLipZ.mono hsub
  have hM0 : 0≤M := by unfold M; positivity
  have hqL (x:E) (hx:x∈B) (y:E) (hy:y∈B) :
      |‖x‖^2/2-‖y‖^2/2|≤R*dist x y := by
    have hx' : ‖x‖≤R := by simpa only [B,mem_closedBall,dist_zero_right] using hx
    have hy' : ‖y‖≤R := by simpa only [B,mem_closedBall,dist_zero_right] using hy
    have heq : ‖x‖^2/2-‖y‖^2/2=(‖x‖-‖y‖)*((‖x‖+‖y‖)/2) := by ring
    rw [heq,abs_mul,abs_of_nonneg (by positivity : 0≤(‖x‖+‖y‖)/2),dist_eq_norm]
    have hsum : (‖x‖+‖y‖)/2≤R := by linarith
    have h := abs_norm_sub_norm_le x y
    exact (mul_le_mul h hsum (by positivity) (norm_nonneg _)).trans_eq (mul_comm _ _)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hz := hZL.dist_le_mul x hx y hy
  rw [Real.coe_toNNReal _ (by positivity : 0≤2*M),Real.dist_eq] at hz
  rw [Real.dist_eq,Real.coe_toNNReal _ (by unfold sphereProfileLipschitzBound; positivity)]
  change |(z x+‖x‖^2/2)-(z y+‖y‖^2/2)|≤(2*M+R)*dist x y
  have heq : (z x+‖x‖^2/2)-(z y+‖y‖^2/2)=(z x-z y)+(‖x‖^2/2-‖y‖^2/2) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (by nlinarith [hqL x hx y hy])

end OutwardTopGraph
#print axioms OutwardTopGraph.normalizedSphereDeviation_lipschitz
