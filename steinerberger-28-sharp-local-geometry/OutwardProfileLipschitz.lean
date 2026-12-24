/- SPDX-License-Identifier: MIT -/
import OutwardAmbientResidual
import Mathlib.Analysis.Convex.Continuous
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Signed actual top-height deviation; square is normalizedTopResidual. -/
def normalizedTopDeviation (K:Set (ℝ×E)) (h T:ℝ) (x:E) : ℝ :=
  normalizedTopHeight K h x-calibratedTopProfile (Module.finrank ℝ E) T x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Height is concave on the full normalized horizontal disk, not merely
on each ray. -/
theorem normalizedTopHeight_concaveOn
    (K:Set (ℝ×E)) (hc:IsCompact K) (hcv:Convex ℝ K) {h R:ℝ}
    (hh:0<h) (hh1:h≤1/2) (hsafe:h*R^2<(1-h)^2)
    (hinner:ballSquared (1-h)⊆K) :
    ConcaveOn ℝ (closedBall (0:E) R) (normalizedTopHeight K h) := by
  let A := closedBall (0:E) (1-h)
  let B := closedBall (0:E) R
  have htop : ConcaveOn ℝ A (top K) := top_concaveOn K hc hcv A (convex_closedBall _ _) fun y hy =>
      ⟨0,vertical_zero_mem K hinner hy⟩
  have hmap (x:E) (hx:x∈B) : Real.sqrt h•x∈A := by
    rw [mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (show 0≤1-h by linarith)).mp
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hh.le]
    have hx' : ‖x‖≤R := by simpa only [B,mem_closedBall,dist_zero_right] using hx
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 2) hh.le).trans hsafe.le
  refine ⟨convex_closedBall _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hh' := htop.2 (hmap x hx) (hmap y hy) ha hb hab
  rw [smul_comm a (Real.sqrt h) x,smul_comm b (Real.sqrt h) y,←smul_add] at hh'
  simp only [smul_eq_mul] at hh' ⊢
  unfold normalizedTopHeight
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  apply (div_le_div_iff_of_pos_right hh).2
  nlinarith only [hh',hab]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The true scaled height is uniformly bounded on any fixed normalized
disk lying inside the physical inner-ball projection. -/
theorem normalizedTopHeight_abs_le
    (K:Set (ℝ×E)) (hc:IsCompact K) (hcv:Convex ℝ K)
    (hm:0<Module.finrank ℝ E) {h R:ℝ}
    (hh:0<h) (hh1:h≤1/2) (hsafe:h*R^2<(1-h)^2)
    (hinner:ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    (hapex:(1+h,(0:E))∈K) :
    ∀ x∈closedBall (0:E) R, |normalizedTopHeight K h x|≤1+2*R^2 := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hm
  obtain ⟨θ₀,hθ₀⟩ := exists_norm_eq (E:=E) (show (0:ℝ)≤1 by norm_num)
  intro x hx
  have hy : Real.sqrt h•x∈closedBall (0:E) (Real.sqrt h*R) := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall,dist_zero_right] using hx) (Real.sqrt_nonneg _)
  obtain ⟨θ,hθ,t,ht,hrepr,_⟩ := horizontal_ray h R hh θ₀ hθ₀ (Real.sqrt h•x) hy
  obtain ⟨_,_,_,hb⟩ := radial_profile_data K hc hcv hh hh1 hsafe hinner houter hapex θ hθ
  unfold normalizedTopHeight
  rw [←hrepr]
  exact hb t ht

def profileLipschitzBound (m:ℕ) (T:ℝ) : ℝ :=
  2*(1+2*(T+2)^2)+(1+ConeCalibration.b (m:ℝ))/T

theorem profileLipschitzBound_pos (m:ℕ) (hm:0<m) {T:ℝ} (hT:0<T) :
    0<profileLipschitzBound m T := by
  unfold profileLipschitzBound
  have hb := ConeCalibration.b_pos (show (0:ℝ)<m by exact_mod_cast hm)
  positivity

omit [MeasurableSpace E] [BorelSpace E] in
/-- Explicit uniform Lipschitz bound on the deviation over the full
calibrated disk, obtained from concavity and a two-unit enlarged disk.
The bound depends only on the fixed dimension and radius, not h or K. -/
theorem normalizedTopDeviation_lipschitz
    (K:Set (ℝ×E)) (hc:IsCompact K) (hcv:Convex ℝ K)
    (hm:0<Module.finrank ℝ E) {h T:ℝ}
    (hh:0<h) (hh1:h≤1/2) (hT:0<T) (hsafe:h*(T+2)^2<(1-h)^2)
    (hinner:ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    (hapex:(1+h,(0:E))∈K) :
    LipschitzOnWith (Real.toNNReal (profileLipschitzBound (Module.finrank ℝ E) T))
      (normalizedTopDeviation K h T) (closedBall (0:E) T) := by
  let m := Module.finrank ℝ E
  let M := 1+2*(T+2)^2
  let B := closedBall (0:E) T
  let z := normalizedTopHeight K h
  let q : E→ℝ := calibratedTopProfile m T
  have hcZ := normalizedTopHeight_concaveOn K hc hcv hh hh1 hsafe hinner
  have hcZ' : ConcaveOn ℝ (ball (0:E) (T+2)) z :=
    hcZ.subset ball_subset_closedBall (convex_ball _ _)
  have hbZ := normalizedTopHeight_abs_le K hc hcv hm hh hh1 hsafe hinner houter hapex
  have hBound (x:E) (hx:dist x 0<T+2) : |z x|≤M :=
    hbZ x (ball_subset_closedBall hx)
  have hLipZ := hcZ'.lipschitzOnWith_of_abs_le (ε:=(1:ℝ)) (by norm_num) hBound
  have hZL : LipschitzOnWith (Real.toNNReal (2*M)) z B := by
    have hsub : B⊆ball (0:E) (T+2-1) := by
      intro x hx
      change dist x 0<T+2-1
      have hh := mem_closedBall.mp hx
      linarith
    simpa only [div_one] using hLipZ.mono hsub
  have hM0 : 0≤M := by unfold M; positivity
  have hm0 : 0<(m:ℝ) := by exact_mod_cast hm
  have hb := ConeCalibration.b_pos hm0
  let L := (1+ConeCalibration.b (m:ℝ))/T
  have hL0 : 0≤L := by unfold L; positivity
  have hqL (x y:E) : |q x-q y|≤L*dist x y := by
    unfold q calibratedTopProfile
    have hEq : 1-(1+ConeCalibration.b (m:ℝ))*(‖x‖/T)-
        (1-(1+ConeCalibration.b (m:ℝ))*(‖y‖/T)) =
        -L*(‖x‖-‖y‖) := by unfold L; ring
    rw [hEq,abs_mul,abs_neg,abs_of_nonneg hL0]
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hL0
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hz := hZL.dist_le_mul x hx y hy
  rw [Real.coe_toNNReal _ (by positivity : 0≤2*M),Real.dist_eq] at hz
  rw [Real.dist_eq,Real.coe_toNNReal _ (profileLipschitzBound_pos m hm hT).le]
  change |(z x-q x)-(z y-q y)|≤(2*M+L)*dist x y
  have heq : (z x-q x)-(z y-q y)=(z x-z y)-(q x-q y) := by ring
  rw [heq]
  have htri := abs_add_le (z x-z y) (-(q x-q y))
  rw [←sub_eq_add_neg,abs_neg] at htri
  exact htri.trans (by nlinarith [hqL x y])

end OutwardTopGraph
#print axioms OutwardTopGraph.normalizedTopHeight_concaveOn
#print axioms OutwardTopGraph.normalizedTopHeight_abs_le
#print axioms OutwardTopGraph.normalizedTopDeviation_lipschitz
