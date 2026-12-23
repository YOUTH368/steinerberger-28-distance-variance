/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
set_option warningAsError true
noncomputable section
namespace ShellVarianceFourth

/-- Fourth coefficient of the product of radial and angular polynomials. -/
def kernelFourth (t x y : ℝ) : ℝ :=
  x^4/24+x^2*y^2/8-y^4/96-t*x^3/48+3*t*x*y^2/32-
    15*t^2*x^2/256+105*t^2*y^2/512-75*t^3*x/1024+75*t^4/32768

theorem fourth_kernel_log_expanded (t A B : ℝ) :
    kernelFourth t (-(t*A+t*B)/2) (t*B-t*A)=
      t^4*(3*(A^4+B^4)/128+5*(A^3*B+A*B^3)/96-17*(A^3+B^3)/384-
      7*A^2*B^2/64+7*(A^2*B+A*B^2)/128+195*(A^2+B^2)/1024-
      225*A*B/512+75*(A+B)/2048+75/32768) := by unfold kernelFourth; ring

def mean1 (j1 : ℝ) : ℝ := -j1-1/8
def mean2 (j1 j2 : ℝ) : ℝ := 3*j2/4-j1^2/4+j1/8-15/128
def mean3 (j1 j2 j3 : ℝ) : ℝ :=
  -7*j3/24+j1*j2/8+5*j2/32-7*j1^2/32+15*j1/128-75/1024
def mean4 (j1 j2 j3 j4 : ℝ) : ℝ :=
  3*j4/64+5*j1*j3/48-7*j2^2/64-17*j3/192+7*j1*j2/64+
    195*j2/512-225*j1^2/512+75*j1/1024+75/32768

def variance2 (j1 j2 : ℝ) : ℝ := j2-j1^2-j1+7/16
def variance3 (j1 j2 j3 : ℝ) : ℝ :=
  -j1^3+5*j1^2/4+5*j1*j2/2-7*j1/8-j2/4-3*j3/2+15/64
def variance4 (j1 j2 j3 j4 : ℝ) : ℝ :=
  -j1^4/8-3*j1^3/4+5*j1^2*j2/4+63*j1^2/32-j1*j2/8-19*j1*j3/12-
    15*j1/32-11*j2^2/16-35*j2/32+5*j3/24+55*j4/48-75/1024
def unscaled4 (j1 j2 j3 j4 L : ℝ) : ℝ :=
  variance4 j1 j2 j3 j4+2*L*variance3 j1 j2 j3+2*L^2*variance2 j1 j2+(2/3)*L^3

/-- The fourth variance coefficient once the actual moment expansion is
established; this identity is algebra alone. -/
theorem variance_fourth_coeff_identity (j1 j2 j3 j4 : ℝ) :
    2*(2*j4/3-2*mean4 j1 j2 j3 j4-2*mean1 j1*mean3 j1 j2 j3-(mean2 j1 j2)^2)=
      variance4 j1 j2 j3 j4 := by
  unfold mean1 mean2 mean3 mean4 variance4
  ring

theorem ball_fourth_coeff_identity :
    mean4 1 2 6 24=45803/32768 ∧ unscaled4 1 2 6 24 0=17525/1024 := by
  unfold mean4 unscaled4 variance4 variance3 variance2
  norm_num

/-- Algebraic fixed-root coefficient, with moment substitutions from the
stationary shell. No claim about a Taylor remainder is encoded here. -/
theorem fixed_root_fourth_coeff_identity (r H : ℝ) :
    unscaled4 (r-1/2) (2*r^2-r-1) (4*r^3-3*r-3) (8*r^4+4*r^3-12*r-12) (r-H)=
      -(2/3)*H^3+(2*r^2-5/8)*H^2+(15*r^2/2-455/32)*H+
        11*r^4/24+289*r^2/32-16363/1024 := by
  unfold unscaled4 variance4 variance3 variance2
  ring

theorem root_gain_closed_identity {r : ℝ} (hr : 1<r) (hr' : r<3/2) :
    -((3/2-r)*(r^2+3*r/2-43/8-129/(16*r)))^2/
      (2*((9-4*r^2)*(4*r^2-3)/(8*r^2))) =
        (2*r-3)*(2*r+3)*(8*r^2-43)^2/(256*(4*r^2-3)) := by
  have h0 : r≠0 := by linarith
  have hsq1 : r^2>1 := by nlinarith only [sq_nonneg (r-1),hr]
  have hsq2 : r^2<(3/2:ℝ)^2 := pow_lt_pow_left₀ hr' (by linarith) (by norm_num : (2:ℕ)≠0)
  have h1 : 9-4*r^2≠0 := by linarith only [hsq2]
  have h2 : 4*r^2-3≠0 := by linarith only [hsq1]
  have h3 : -27+r^2*48-r^4*16≠0 := by
    rw [show -27+r^2*48-r^4*16=(9-4*r^2)*(4*r^2-3) by ring]
    exact mul_ne_zero h1 h2
  have h4 : -3+r^2*4≠0 := by
    rw [show -3+r^2*4=4*r^2-3 by ring]
    exact h2
  field_simp [h0,h1,h2]
  ring_nf
  field_simp [h3,h4]
  ring

#print axioms fourth_kernel_log_expanded
#print axioms variance_fourth_coeff_identity
#print axioms ball_fourth_coeff_identity
#print axioms fixed_root_fourth_coeff_identity
#print axioms root_gain_closed_identity
/-- Closed displacement coefficient for a stationary root. -/
theorem root_shift_closed_identity {r : ℝ} (hr : 1<r) (hr' : r<3/2) :
    -((3/2-r)*(r^2+3*r/2-43/8-129/(16*r)))/
      ((9-4*r^2)*(4*r^2-3)/(8*r^2)) = r*(43-8*r^2)/(4*(4*r^2-3)) := by
  have h0 : r≠0 := by linarith
  have hsq1 : r^2>1 := by nlinarith only [sq_nonneg (r-1),hr]
  have hsq2 : r^2<(3/2:ℝ)^2 := pow_lt_pow_left₀ hr' (by linarith) (by norm_num : (2:ℕ)≠0)
  have h1 : 9-4*r^2≠0 := by linarith only [hsq2]
  have h2 : 4*r^2-3≠0 := by linarith only [hsq1]
  have h3 : -27+r^2*48-r^4*16≠0 := by
    rw [show -27+r^2*48-r^4*16=(9-4*r^2)*(4*r^2-3) by ring]
    exact mul_ne_zero h1 h2
  have h4 : -3+r^2*4≠0 := by
    rw [show -3+r^2*4=4*r^2-3 by ring]
    exact h2
  field_simp [h0,h1,h2]
  ring_nf
  field_simp [h3,h4]
  ring

/-- Quantitative quartic value error from a local coefficient Taylor pair
and the third-order residual difference. The parameter difference can be
bounded by Mt; no higher optimizer displacement rate is required. -/
theorem local_quartic_value_error
    {t δ a beta A B K M V V0 cDiff bDiff RDiff : ℝ}
    (ht : 0 ≤ t) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hδ : |δ| ≤ M*t)
    (hc : |cDiff-a*δ^2| ≤ A*|δ|^3)
    (hb : |bDiff-beta*δ| ≤ B*δ^2)
    (hr : |RDiff| ≤ K*t^4*|δ|)
    (he : V-V0=t^2*cDiff+t^3*bDiff+RDiff) :
    |V-V0-(a*t^2*δ^2+beta*t^3*δ)| ≤ (A*M^3+B*M^2+K*M)*t^5 := by
  have hd3 := pow_le_pow_left₀ (abs_nonneg δ) hδ 3
  rw [mul_pow] at hd3
  have hd2 := pow_le_pow_left₀ (abs_nonneg δ) hδ 2
  rw [sq_abs,mul_pow] at hd2
  have hc' : |t^2*(cDiff-a*δ^2)| ≤ A*M^3*t^5 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    have h1 := mul_le_mul_of_nonneg_left hc (sq_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left hd3 (show 0 ≤ t^2*A by positivity)
    nlinarith only [h1,h2]
  have hb' : |t^3*(bDiff-beta*δ)| ≤ B*M^2*t^5 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht 3)]
    have h1 := mul_le_mul_of_nonneg_left hb (pow_nonneg ht 3)
    have h2 := mul_le_mul_of_nonneg_left hd2 (show 0 ≤ t^3*B by positivity)
    nlinarith only [h1,h2]
  have hr' : |RDiff| ≤ K*M*t^5 :=
    hr.trans (by nlinarith only [mul_le_mul_of_nonneg_left hδ (show 0 ≤ K*t^4 by positivity)])
  rw [show V-V0-(a*t^2*δ^2+beta*t^3*δ)=
      t^2*(cDiff-a*δ^2)+t^3*(bDiff-beta*δ)+RDiff by rw [he]; ring]
  have htri := abs_add_le (t^2*(cDiff-a*δ^2)+t^3*(bDiff-beta*δ)) RDiff
  have htri2 := abs_add_le (t^2*(cDiff-a*δ^2)) (t^3*(bDiff-beta*δ))
  nlinarith only [htri,htri2,hc',hb',hr']

/-- Comparing an optimizer with the exact quadratic-optimal trial shift,
one obtains O(t^5) optimal-value error, without needing a sharper bound on
the displacement. Inputs are the local quartic value error estimates. -/
theorem finite_fourth_value_sandwich
    {t a beta C δ Vx Vy V0 : ℝ} (ha : 0<a) (hCmp : Vx ≤ Vy)
    (hX : |Vx-V0-(a*t^2*δ^2+beta*t^3*δ)| ≤ C*t^5)
    (hY : |Vy-V0-(a*t^2*((-beta/(2*a))*t)^2+beta*t^3*((-beta/(2*a))*t))| ≤ C*t^5) :
    |Vx-V0+(beta^2/(4*a))*t^4| ≤ C*t^5 := by
  have hEqX : a*t^2*δ^2+beta*t^3*δ+(beta^2/(4*a))*t^4=
      a*t^2*(δ+beta*t/(2*a))^2 := by field_simp [ha.ne']; ring
  have hEqY : a*t^2*((-beta/(2*a))*t)^2+beta*t^3*((-beta/(2*a))*t)=
      -(beta^2/(4*a))*t^4 := by field_simp [ha.ne']; ring
  have hx0 : 0 ≤ a*t^2*(δ+beta*t/(2*a))^2 := by positivity
  rw [hEqY] at hY
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hX).1,hEqX,hx0]
  · linarith only [(abs_le.mp hY).2,hCmp]

#print axioms root_shift_closed_identity
#print axioms local_quartic_value_error
#print axioms finite_fourth_value_sandwich
end ShellVarianceFourth
