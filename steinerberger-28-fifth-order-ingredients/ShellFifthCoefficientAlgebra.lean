/- SPDX-License-Identifier: MIT -/
import ShellFourthCoefficientAlgebra
set_option warningAsError true
noncomputable section
namespace ShellVarianceFifth
open ShellVarianceFourth

/-- Homogeneous fifth coefficient of the angular-radial Taylor product. -/
def kernelFifth (t x y : ℝ) : ℝ :=
  14865*t^5/262144+75*t^4*x/32768-75*t^3*x^2/2048+1785*t^3*y^2/4096-
    5*t^2*x^3/256+105*t^2*x*y^2/512-t*x^4/192+3*t*x^2*y^2/64-
    13*t*y^4/256+x^5/120+x^3*y^2/24-x*y^4/96

theorem fifth_kernel_log_expanded (t A B : ℝ) :
    kernelFifth t (-(t*A+t*B)/2) (t*B-t*A)=
      t^5*(-(A^5+B^5)/3840-17*(A^4*B+A*B^4)/768-
        121*(A^4+B^4)/3072+7*(A^3*B^2+A^2*B^3)/384+
        155*(A^3*B+A*B^3)/768-205*(A^3+B^3)/2048-
        169*A^2*B^2/512+225*(A^2*B+A*B^2)/2048+
        3495*(A^2+B^2)/8192-3645*A*B/4096-
        75*(A+B)/65536+14865/262144) := by
  unfold kernelFifth
  ring

def mean5 (j1 j2 j3 j4 j5 : ℝ) : ℝ :=
  -3645*j1^2/4096+225*j1*j2/1024+155*j1*j3/384-17*j1*j4/384-
    75*j1/32768-169*j2^2/512+7*j2*j3/192+3495*j2/4096-
    205*j3/1024-121*j4/1536-j5/1920+14865/262144

def variance5 (j1 j2 j3 j4 j5 : ℝ) : ℝ :=
  -7*j1^4/32+j1^3*j2/8-49*j1^3/32+19*j1^2*j2/16+j1^2*j3/8+
    435*j1^2/128-13*j1*j2^2/16+21*j1*j2/64-85*j1*j3/48+
    35*j1*j4/96+75*j1/512+51*j2^2/64+35*j2*j3/48-
    375*j2/128+119*j3/192+65*j4/192-17*j5/32-1065/4096

/-- Algebraic fifth coefficient of unnormalized pair-distance variance. -/
def unscaled5 (j1 j2 j3 j4 j5 L : ℝ) : ℝ :=
  variance5 j1 j2 j3 j4 j5+2*L*variance4 j1 j2 j3 j4+
    2*L^2*variance3 j1 j2 j3+(4/3)*L^3*variance2 j1 j2+L^4/3

theorem variance_fifth_coeff_identity (j1 j2 j3 j4 j5 : ℝ) :
    2*(-(4/15)*j5-2*mean5 j1 j2 j3 j4 j5-
      2*mean1 j1*mean4 j1 j2 j3 j4-2*mean2 j1 j2*mean3 j1 j2 j3)=
      variance5 j1 j2 j3 j4 j5 := by
  unfold mean1 mean2 mean3 mean4 mean5 variance5
  ring

theorem ball_fifth_coeff_identity :
    mean5 1 2 6 24 120= -(358407/262144) ∧
      unscaled5 1 2 6 24 120 0= -(185905/4096) := by
  unfold mean5 unscaled5 variance5 variance4 variance3 variance2
  norm_num

/-- Exact recurrence substitution at the stationary shell root. -/
theorem fixed_root_fifth_moment_identity {r : ℝ} (_hr : r≠0) :
    5*(8*r^4+4*r^3-12*r-12)-((3/2-r)/(2*r))*(2*r)^5 =
      16*r^5+16*r^4+20*r^3-60*r-60 := by
  field_simp [_hr]
  ring

theorem fixed_root_fifth_coeff_identity (r H : ℝ) :
    unscaled5 (r-1/2) (2*r^2-r-1) (4*r^3-3*r-3) (8*r^4+4*r^3-12*r-12)
        (16*r^5+16*r^4+20*r^3-60*r-60) (r-H)=
      H^4/3+H^3*(5/12-4*r^2/3)+H^2*(455/32-15*r^2/2)+
        H*(-11*r^4/12-289*r^2/16+16363/512)+19*r^4/32-2713*r^2/128+132251/4096 := by
  unfold unscaled5 variance5 variance4 variance3 variance2
  ring

#print axioms fifth_kernel_log_expanded
#print axioms variance_fifth_coeff_identity
#print axioms ball_fifth_coeff_identity
#print axioms fixed_root_fifth_moment_identity
#print axioms fixed_root_fifth_coeff_identity
end ShellVarianceFifth
