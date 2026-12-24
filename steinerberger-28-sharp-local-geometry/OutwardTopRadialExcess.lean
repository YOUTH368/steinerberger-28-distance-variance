/- SPDX-License-Identifier: MIT -/
import SharpFullProfileEndpoint
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Signed squared radial excess, evaluated on the genuine upper graph at
square-root horizontal scale, divided by twice the Hausdorff height. -/
def normalizedTopSquaredRadialExcess (K:Set (ℝ×E)) (h:ℝ) (x:E) : ℝ :=
  ((top K (Real.sqrt h•x))^2+h*‖x‖^2-1)/(2*h)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Exact reduction to the normalized upper profile. -/
theorem top_squared_radial_excess_eq (K:Set (ℝ×E)) {h:ℝ} (hh:0<h) (x:E) :
    normalizedTopSquaredRadialExcess K h x =
      normalizedTopHeight K h x+‖x‖^2/2+h*(normalizedTopHeight K h x)^2/2 := by
  unfold normalizedTopSquaredRadialExcess normalizedTopHeight
  field_simp
  ring

/-- Explicit radial profile, cone inside the calibrated disk and zero
outside it. It is signed: the negative annulus corresponds to a deficit
of the upper graph relative to the ball. -/
def calibratedRadialExcessProfile (e:E) (x:(ℝ∙e)ᗮ) : ℝ :=
  calibratedFullTopProfile e x+‖x‖^2/2

omit [MeasurableSpace E] [BorelSpace E] in
theorem calibrated_radial_excess_formula (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    (x:(ℝ∙e)ᗮ) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    let c := (1+T^2/2)/T
    calibratedRadialExcessProfile e x=if ‖x‖≤T then 1-c*‖x‖+‖x‖^2/2 else 0 := by
  dsimp only
  unfold calibratedRadialExcessProfile calibratedFullTopProfile
  dsimp only
  rw [(calibrated_full_profile_join e he hd).2.2 x]
  by_cases h : ‖x‖≤calibratedRadius (Module.finrank ℝ E:ℝ)
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem calibrated_full_top_abs_bound (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {R:ℝ} (hR:0≤R) (x:(ℝ∙e)ᗮ) (hx:‖x‖≤R) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    let c := (1+T^2/2)/T
    |calibratedFullTopProfile e x|≤1+|c| * R+R^2/2 := by
  dsimp only
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  let c := (1+T^2/2)/T
  unfold calibratedFullTopProfile
  dsimp only
  rw [(calibrated_full_profile_join e he hd).2.2 x]
  split
  · change |1-c*‖x‖|≤1+|c| * R+R^2/2
    calc
      |1-c*‖x‖|≤|(1:ℝ)|+|c*‖x‖| := abs_sub _ _
      _=1+|c| * ‖x‖ := by rw [abs_mul,abs_of_nonneg (norm_nonneg x),abs_one]
      _≤1+|c| * R+R^2/2 := by
        have H := mul_le_mul_of_nonneg_left hx (abs_nonneg c)
        nlinarith [sq_nonneg R]
  · change |(-‖x‖^2/2 : ℝ)|≤1+|c| * R+R^2/2
    rw [abs_of_nonpos (by nlinarith [sq_nonneg ‖x‖] : -‖x‖^2/2≤0)]
    have H := pow_le_pow_left₀ (norm_nonneg x) hx 2
    nlinarith [mul_nonneg (abs_nonneg c) hR]

end OutwardTopGraph
#print axioms OutwardTopGraph.top_squared_radial_excess_eq
#print axioms OutwardTopGraph.calibrated_radial_excess_formula
#print axioms OutwardTopGraph.calibrated_full_top_abs_bound
