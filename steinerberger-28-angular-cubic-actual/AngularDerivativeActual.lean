import ActualAngleCubicVariance
import ShellRadialCubic
/- SPDX-License-Identifier: MIT -/
import AngularCubic
import ShellMeanProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue

set_option warningAsError true
noncomputable section
open Set
namespace VarianceAngularDerivative

open VarianceAngularCubic

def poly6 (x : ℝ) : ℝ := 1-x^2/8-5*x^4/128-21*x^6/1024

def poly6Deriv (x : ℝ) : ℝ := -x/4-5*x^3/32-63*x^5/512

def symSqrtDeriv (x : ℝ) : ℝ :=
  -x/(4*Real.sqrt (1-x^2)*symSqrt x)

theorem poly6_hasDerivAt (x : ℝ) : HasDerivAt poly6 (poly6Deriv x) x := by
  have h := ((((hasDerivAt_const x (1:ℝ)).sub
    (((hasDerivAt_id' x).pow 2).div_const 8)).sub
    ((((hasDerivAt_id' x).pow 4).const_mul 5).div_const 128)).sub
    ((((hasDerivAt_id' x).pow 6).const_mul 21).div_const 1024))
  convert h using 1
  case e'_4 => rfl
  case e'_5 => rfl
  case e'_8 => rfl
  case e'_9 => norm_num [poly6Deriv]; ring

/-- The true symmetric square-root derivative, expressed using the positive
square root of 1-x² and the symmetric mean itself. -/
theorem symSqrt_hasDerivAt {x : ℝ} (hx : |x| < 1) :
    HasDerivAt symSqrt (symSqrtDeriv x) x := by
  have hl : -1 < x := (abs_lt.mp hx).1
  have hu : x < 1 := (abs_lt.mp hx).2
  let a := Real.sqrt (1+x)
  let b := Real.sqrt (1-x)
  let s := Real.sqrt (1-x^2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hs : a*b = s := by
    dsimp [a,b,s]
    rw [← Real.sqrt_mul (by linarith : 0 ≤ 1+x)]
    congr 1
    ring
  have h1 := (Real.hasDerivAt_sqrt (show 1+x ≠ 0 by linarith)).comp x
    ((hasDerivAt_id' x).const_add 1)
  have h2 := (Real.hasDerivAt_sqrt (show 1-x ≠ 0 by linarith)).comp x
    ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))
  have h := (h1.add h2).div_const 2
  change HasDerivAt symSqrt _ x at h
  refine h.congr_deriv ?_
  change ((1/(2*a))*1+(1/(2*b))*(0-1))/2 = _
  unfold symSqrtDeriv symSqrt
  change _ = -x/(4*s*((a+b)/2))
  rw [← hs]
  field_simp [ha.ne',hb.ne', (show a+b ≠ 0 by positivity)]
  have haa : a^2=1+x := Real.sq_sqrt (by linarith)
  have hbb : b^2=1-x := Real.sq_sqrt (by linarith)
  nlinarith only [haa,hbb]

private theorem products_at_least_half {x : ℝ} (hx : |x| < 1) :
    1/2 ≤ symSqrt x ∧ symSqrt x ≤ 1 := by
  have hl : -1 < x := (abs_lt.mp hx).1
  have hu : x < 1 := (abs_lt.mp hx).2
  have ha : 0 ≤ Real.sqrt (1+x) := Real.sqrt_nonneg _
  have hb : 0 ≤ Real.sqrt (1-x) := Real.sqrt_nonneg _
  have hs : Real.sqrt (1+x)*Real.sqrt (1-x)=Real.sqrt (1-x^2) := by
    rw [← Real.sqrt_mul (by linarith : 0≤1+x)]
    congr 1
    ring
  have hs1 : Real.sqrt (1-x^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hs0 : 0 ≤ Real.sqrt (1-x^2) := Real.sqrt_nonneg _
  have hS : symSqrt x ^2 = (1+Real.sqrt (1-x^2))/2 := by
    unfold symSqrt
    nlinarith only [Real.sq_sqrt (by linarith : 0≤1+x),Real.sq_sqrt (by linarith : 0≤1-x),hs]
  have hS0 : 0 ≤ symSqrt x := by unfold symSqrt; positivity
  constructor <;> nlinarith

/-- The derivative of the octic remainder is controlled, including at arbitrarily
small distance to the singular endpoints. The factor sqrt(1-x²) is kept on the
left; later composition with the hyperbolic contrast will cancel it. -/
theorem symmetric_sqrt_derivative_remainder {x : ℝ} (hx : |x| < 1) :
    |symSqrtDeriv x-poly6Deriv x| * Real.sqrt (1-x^2) ≤ 2*|x|^7 := by
  let y := x^2
  let S := symSqrt x
  let s := Real.sqrt (1-y)
  let P := 1-y/2-y^2/8
  let T := 1-y/8-5*y^2/128
  let Q := 1+5*y/8+63*y^2/128
  have h0 : 0 ≤ y := sq_nonneg _
  have h1 : y < 1 := by
    dsimp [y]
    simpa only [one_pow,sq_abs] using pow_lt_pow_left₀ hx (abs_nonneg x) (show 2 ≠ 0 by decide)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hS := products_at_least_half hx
  have hS0 : 0 < S := by dsimp [S]; linarith [hS.1]
  have hy2 : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1.le 2
  have hy4 : y^4 ≤ y^3 := by nlinarith only [mul_le_mul_of_nonneg_left h1.le (pow_nonneg h0 3)]
  have hy5 : y^5 ≤ y^3 := by nlinarith only [mul_le_mul_of_nonneg_left hy2 (pow_nonneg h0 3)]
  have hy6 : y^6 ≤ y^3 := by
    have h3 : y^3 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1.le 3
    nlinarith only [mul_le_mul_of_nonneg_left h3 (pow_nonneg h0 3)]
  have hP : |s-P| ≤ y^3/2 := by
    have h := ShellMeanTaylor.sqrt_remainder y h0 h1.le
    change |s-P| ≤ _
    rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp h.1))]
    linarith [h.2]
  have hT : |S-T| ≤ y^3/2 := by
    have h := ShellAngularOctic.symmetric_sqrt_octic hx.le
    dsimp only at h
    rw [show x^4=y^2 by dsimp [y]; ring, show x^6=y^3 by dsimp [y]; ring,
      show x^8=y^4 by dsimp [y]; ring] at h
    change 0 ≤ T-21*y^3/1024-S ∧ T-21*y^3/1024-S ≤ (1/4)*y^4 at h
    have hST : S ≤ T := by linarith [pow_nonneg h0 3,h.1]
    rw [abs_of_nonpos (sub_nonpos.mpr hST)]
    linarith [h.2,hy4,pow_nonneg h0 3]
  have hT0 : 0 ≤ T := by dsimp [T]; linarith [h1.le,hy2]
  have hT1 : T ≤ 1 := by dsimp [T]; linarith [h0,sq_nonneg y]
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ3 : Q ≤ 3 := by dsimp [Q]; linarith [h1.le,hy2]
  have hProd : |s*S-P*T| ≤ y^3 := by
    rw [show s*S-P*T=s*(S-T)+(s-P)*T by ring]
    calc
      _ ≤ |s*(S-T)|+|(s-P)*T| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg hT0]
        have h₁ := mul_le_mul hs1 hT (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
        have h₂ := mul_le_mul hP hT1 hT0 (by positivity : 0≤y^3/2)
        linarith
  have hPoly : |P*T*Q-1| ≤ y^3/2 := by
    have he : P*T*Q-1 =
        315*y^6/131072+667*y^5/32768-379*y^4/16384-43*y^3/128 := by
      dsimp [P,T,Q]; ring
    rw [he,abs_le]
    constructor <;> linarith [hy4,hy5,hy6,pow_nonneg h0 3,pow_nonneg h0 4,pow_nonneg h0 5,pow_nonneg h0 6]
  have hRes : |s*S*Q-1| ≤ 4*y^3 := by
    rw [show s*S*Q-1=(s*S-P*T)*Q+(P*T*Q-1) by ring]
    calc
      _ ≤ |(s*S-P*T)*Q|+|P*T*Q-1| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg hQ0]
        have h := mul_le_mul hProd hQ3 hQ0 (pow_nonneg h0 3)
        linarith [pow_nonneg h0 3]
  have hEq : symSqrtDeriv x-poly6Deriv x = x*(s*S*Q-1)/(4*s*S) := by
    unfold symSqrtDeriv poly6Deriv
    change -x/(4*s*S)-(-x/4-5*x^3/32-63*x^5/512) = _
    dsimp [Q,y]
    field_simp [hs.ne',hS0.ne']
    ring
  rw [hEq,abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤4*s*S)]
  change |x| * |s*S*Q-1|/(4*s*S)*s ≤ 2*|x|^7
  have hc : |x| * |s*S*Q-1|/(4*s*S)*s = |x| * |s*S*Q-1|/(4*S) := by
    field_simp [hs.ne',hS0.ne']
  rw [hc]
  apply (div_le_iff₀ (by positivity)).mpr
  have hY : y^3 = |x|^6 := by dsimp [y]; rw [← pow_mul, show 2*3=6 by decide,← abs_pow,abs_of_nonneg (by positivity : 0≤x^6)]
  have hh := mul_le_mul_of_nonneg_left hRes (abs_nonneg x)
  rw [hY] at hh
  have hh' : |x| * |s*S*Q-1| ≤ 4*|x|^7 := by linarith only [hh]
  have hS' : 1/2 ≤ S := hS.1
  nlinarith only [hh',mul_le_mul_of_nonneg_left hS' (show 0≤8*|x|^7 by positivity)]

#print axioms poly6_hasDerivAt
#print axioms symSqrt_hasDerivAt
#print axioms symmetric_sqrt_derivative_remainder


def sechArg (z : ℝ) : ℝ := (Real.cosh z)⁻¹

def sechArgDeriv (z : ℝ) : ℝ := -Real.sinh z/(Real.cosh z)^2

def angularResidual (z c : ℝ) : ℝ :=
  symSqrt (sechArg z*c)-poly6 (sechArg z*c)

theorem sechArg_bound (z : ℝ) : 0 < sechArg z ∧ sechArg z ≤ 1 := by
  exact ⟨inv_pos.mpr (Real.cosh_pos z), (inv_le_one₀ (Real.cosh_pos z)).mpr (Real.one_le_cosh z)⟩

theorem sechArg_hasDerivAt (z : ℝ) : HasDerivAt sechArg (sechArgDeriv z) z := by
  exact ((Real.hasDerivAt_cosh z).inv (Real.cosh_pos z).ne')

theorem sechArgDeriv_sq (z : ℝ) :
    (sechArgDeriv z)^2 = (sechArg z)^2*(1-(sechArg z)^2) := by
  unfold sechArgDeriv sechArg
  field_simp [(Real.cosh_pos z).ne']
  nlinarith only [Real.cosh_sq_sub_sinh_sq z]

/-- Derivative of the composed angular remainder. The sech derivative
cancels the apparent square-root singularity uniformly, even near |c|=1. -/
theorem angularResidual_hasDerivAt_bound {c : ℝ} (hc : |c| < 1) (z : ℝ) :
    ∃ D : ℝ, HasDerivAt (fun z => angularResidual z c) D z ∧ |D| ≤ 2*|c|^8 := by
  let a := sechArg z
  let w := a*c
  let g := symSqrtDeriv w-poly6Deriv w
  let s := Real.sqrt (1-w^2)
  let v := sechArgDeriv z
  have ha := sechArg_bound z
  have hwc : |w| ≤ |c| := by
    dsimp [w]
    rw [abs_mul,abs_of_pos ha.1]
    simpa using mul_le_mul_of_nonneg_right ha.2 (abs_nonneg c)
  have hw : |w| < 1 := hwc.trans_lt hc
  have hs : 0 < s := Real.sqrt_pos.mpr (by
    have h := pow_lt_pow_left₀ hw (abs_nonneg w) (show 2 ≠ 0 by decide)
    rw [sq_abs,one_pow] at h
    linarith)
  have ha2 : a^2 ≤ 1 := by simpa using pow_le_pow_left₀ ha.1.le ha.2 2
  have h1 : v^2 ≤ 1-a^2 := by
    rw [sechArgDeriv_sq z]
    simpa using mul_le_mul_of_nonneg_right ha2 (sub_nonneg.mpr ha2)
  have hw2 : w^2 ≤ a^2 := by
    have hc2 : c^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg c) hc.le 2
    dsimp [w]
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left hc2 (sq_nonneg a)
  have hv : |v| ≤ s := by
    apply (sq_le_sq₀ (abs_nonneg v) hs.le).mp
    rw [sq_abs,Real.sq_sqrt (by
      have h := pow_lt_pow_left₀ hw (abs_nonneg w) (show 2 ≠ 0 by decide)
      rw [sq_abs,one_pow] at h
      linarith)]
    linarith
  have hder : HasDerivAt (fun z => angularResidual z c) (g*(v*c)) z := by
    have hΔ := (symSqrt_hasDerivAt hw).sub (poly6_hasDerivAt w)
    have hA := (sechArg_hasDerivAt z).mul_const c
    exact hΔ.comp z hA
  refine ⟨g*(v*c),hder,?_⟩
  have hG : |g| * s ≤ 2*|w|^7 := symmetric_sqrt_derivative_remainder hw
  have h1' : |g| * |v| ≤ 2*|w|^7 :=
    (mul_le_mul_of_nonneg_left hv (abs_nonneg g)).trans hG
  have h2' : |w|^7 ≤ |c|^7 := pow_le_pow_left₀ (abs_nonneg w) hwc 7
  rw [abs_mul,abs_mul,← mul_assoc]
  calc
    _ ≤ (2*|w|^7)*|c| := mul_le_mul_of_nonneg_right h1' (abs_nonneg c)
    _ ≤ (2*|c|^7)*|c| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2' (by norm_num)) (abs_nonneg c)
    _ = _ := by ring

/-- Global uniform Lipschitz bound in the log-contrast variable, for interior
angular cosine c; no derivative of a spherical density is needed. -/
theorem angularResidual_lipschitz_interior {c : ℝ} (hc : |c| < 1) (x y : ℝ) :
    |angularResidual x c-angularResidual y c| ≤ (2*|c|^8)*|x-y| := by
  have hdiff (z : ℝ) (_ : z ∈ (univ : Set ℝ)) :
      DifferentiableAt ℝ (fun z => angularResidual z c) z :=
    (angularResidual_hasDerivAt_bound hc z).choose_spec.1.differentiableAt
  have hbound (z : ℝ) (_ : z ∈ (univ : Set ℝ)) :
      ‖deriv (fun z => angularResidual z c) z‖ ≤ 2*|c|^8 := by
    obtain ⟨D,hder,hD⟩ := angularResidual_hasDerivAt_bound hc z
    rw [hder.deriv,Real.norm_eq_abs]
    exact hD
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- The same Lipschitz bound extends by continuity in c through both endpoints
of the spherical angular support. -/
theorem angularResidual_lipschitz {c : ℝ} (hc : |c| ≤ 1) (x y : ℝ) :
    |angularResidual x c-angularResidual y c| ≤ (2*|c|^8)*|x-y| := by
  open Filter in
  let C (n : ℕ) := c*(1-1/((n:ℝ)+1))
  have hC : ∀ n, |C n| < 1 := by
    intro n
    have h1 : 0 < (1:ℝ)/((n:ℝ)+1) := by positivity
    have h2 : (1:ℝ)/((n:ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have h3 : 0 ≤ 1-1/((n:ℝ)+1) := by linarith
    dsimp [C]
    rw [abs_mul,abs_of_nonneg h3]
    have h := mul_le_mul_of_nonneg_right hc h3
    linarith
  open Filter in
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  open Filter in
  have hLim : Tendsto C atTop (nhds c) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub ht
    simpa [C] using h.const_mul c
  have hl : Continuous (fun c => |angularResidual x c-angularResidual y c|) := by
    unfold angularResidual symSqrt poly6
    fun_prop
  have hr : Continuous (fun c : ℝ => (2*|c|^8)*|x-y|) := by fun_prop
  exact le_of_tendsto_of_tendsto (hl.continuousAt.tendsto.comp hLim)
    (hr.continuousAt.tendsto.comp hLim) (Filter.Eventually.of_forall fun n => angularResidual_lipschitz_interior (hC n) x y)

#print axioms sechArgDeriv_sq
#print axioms angularResidual_hasDerivAt_bound
#print axioms angularResidual_lipschitz

end VarianceAngularDerivative

namespace VarianceAngularDerivative

open MeasureTheory VarianceAngularCubic

theorem supportedMoment_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ c ∂μ, |c| ≤ 1) (k : ℕ) : Integrable (fun c => c^k) μ := by
  apply (integrable_const (1:ℝ)).mono' (by fun_prop)
  filter_upwards [hs] with c hc
  simpa [Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg c) hc k

private theorem poly6_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ c ∂μ, |c| ≤ 1) (B : ℝ) : Integrable (fun c => poly6 (B*c)) μ := by
  have h (k : ℕ) := supportedMoment_integrable μ hs k
  have he : (fun c => poly6 (B*c)) =
      fun c => 1-(B^2/8)*c^2-(5*B^4/128)*c^4-(21*B^6/1024)*c^6 := by
    funext c
    unfold poly6
    ring
  rw [he]
  exact (((integrable_const _).sub ((h 2).const_mul _)).sub ((h 4).const_mul _)).sub ((h 6).const_mul _)

private theorem symSqrt_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ c ∂μ, |c| ≤ 1) {B : ℝ} (hB : |B| ≤ 1) :
    Integrable (fun c => symSqrt (B*c)) μ := by
  apply (integrable_const (Real.sqrt 2)).mono' (by unfold symSqrt; fun_prop)
  filter_upwards [hs] with c hc
  have h : |B*c| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hB (abs_nonneg c) hc
  have h1 := Real.sqrt_le_sqrt (show 1+B*c ≤ 2 by linarith [(abs_le.mp h).2])
  have h2 := Real.sqrt_le_sqrt (show 1-B*c ≤ 2 by linarith [(abs_le.mp h).1])
  rw [Real.norm_of_nonneg (by unfold symSqrt; positivity)]
  unfold symSqrt
  linarith

theorem angularResidual_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ c ∂μ, |c| ≤ 1) (z : ℝ) :
    Integrable (fun c => angularResidual z c) μ := by
  have ha := sechArg_bound z
  have hB : |sechArg z| ≤ 1 := by rw [abs_of_pos ha.1]; exact ha.2
  exact (symSqrt_integrable μ hs hB).sub (poly6_integrable μ hs _)

/-- Integration preserves the eighth-moment Lipschitz constant of the
composed angular remainder under any supported probability measure. -/
theorem integrated_angularResidual_lipschitz (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ c ∂μ, |c| ≤ 1) (x y : ℝ) :
    |(∫ c, angularResidual x c ∂μ)-(∫ c, angularResidual y c ∂μ)| ≤
      (2*|x-y|)*(∫ c, c^8 ∂μ) := by
  have hx := angularResidual_integrable μ hs x
  have hy := angularResidual_integrable μ hs y
  rw [← integral_sub hx hy]
  have hI := (supportedMoment_integrable μ hs 8).const_mul (2*|x-y|)
  have hPt : ∀ᵐ c ∂μ, ‖angularResidual x c-angularResidual y c‖ ≤ (2*|x-y|)*c^8 := by
    filter_upwards [hs] with c hc
    rw [Real.norm_eq_abs]
    have h := angularResidual_lipschitz hc x y
    rw [← abs_pow,abs_of_nonneg (by positivity : 0≤c^8)] at h
    linarith only [h]
  have h := norm_integral_le_of_norm_le hI hPt
  rw [Real.norm_eq_abs,integral_const_mul] at h
  exact h

theorem actual_angularResidual_eq (n : ℕ) (hn : 2 ≤ n) (z : ℝ) :
    (∫ c, angularResidual z c ∂ActualSphereAngle.angleLaw n) =
      (∫ c, Real.sqrt (1-sechArg z*c) ∂ActualSphereAngle.angleLaw n) -
        VarianceRadialError.cubic ((n:ℝ)+1) (sechArg z) := by
  let μ := ActualSphereAngle.angleLaw n
  let _ : IsProbabilityMeasure μ := ActualSphereAngle.angleLaw_probability n
  let B := sechArg z
  let d : ℝ := (n:ℝ)+1
  have ha := sechArg_bound z
  have hB : |B| ≤ 1 := by rw [show B=sechArg z by rfl,abs_of_pos ha.1]; exact ha.2
  have hs := ActualSphereAngle.ae_angleLaw_le_one n
  have hsym : MeasurePreserving (fun c : ℝ => -c) μ μ :=
    ⟨measurable_neg, ActualSphereAngle.angleLaw_symmetric n⟩
  obtain ⟨h₂,h₄,h₆⟩ := ActualSphereAngle.angleLaw_two_four_six hn
  have hi := symSqrt_integrable μ hs hB
  have hp := poly6_integrable μ hs B
  have hI (k : ℕ) := supportedMoment_integrable μ hs k
  have hMean := angular_mean_eq_symSqrt μ hB hs hsym
  have hPoly : (∫ c, poly6 (B*c) ∂μ) = VarianceRadialError.cubic d B := by
    have he : (fun c => poly6 (B*c)) =
      fun c => 1-(B^2/8)*c^2-(5*B^4/128)*c^4-(21*B^6/1024)*c^6 := by
      funext c; unfold poly6; ring
    have hIp2 := (integrable_const (1:ℝ)).sub ((hI 2).const_mul (B^2/8))
    have hIp4 := hIp2.sub ((hI 4).const_mul (5*B^4/128))
    have hμ : μ.real Set.univ = 1 := by simp [Measure.real]
    erw [he, integral_sub hIp4 ((hI 6).const_mul _),integral_sub hIp2 ((hI 4).const_mul _),
      integral_sub (integrable_const _) ((hI 2).const_mul _)]
    change (∫ _, (1:ℝ) ∂μ) - (∫ c, (B^2/8)*c^2 ∂μ) -
      (∫ c, (5*B^4/128)*c^4 ∂μ) - (∫ c, (21*B^6/1024)*c^6 ∂μ) = _
    change (∫ c, c^2 ∂μ) = 1/((n:ℝ)+1) at h₂
    change (∫ c, c^4 ∂μ) = 3/(((n:ℝ)+1)*((n:ℝ)+3)) at h₄
    change (∫ c, c^6 ∂μ) = 15/(((n:ℝ)+1)*((n:ℝ)+3)*((n:ℝ)+5)) at h₆
    rw [integral_const, hμ, one_smul, integral_const_mul, integral_const_mul,integral_const_mul,h₂,h₄,h₆]
    unfold VarianceRadialError.cubic
    dsimp [d]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  change (∫ c, symSqrt (B*c)-poly6 (B*c) ∂μ) =
      (∫ c, Real.sqrt (1-B*c) ∂μ)-VarianceRadialError.cubic d B
  rw [integral_sub hi hp,hPoly,hMean]

/-- The true spherical angular mean minus its cubic approximation, with
the actual contrast sech z, is globally Lipschitz with an explicit O(d⁻⁴)
constant in z. -/
theorem actual_angular_mean_cubic_residual_lipschitz {n : ℕ} (hn : 2 ≤ n) (x y : ℝ) :
    let d : ℝ := (n:ℝ)+1
    let err (z : ℝ) :=
      (∫ c, Real.sqrt (1-sechArg z*c) ∂ActualSphereAngle.angleLaw n) -
        VarianceRadialError.cubic d (sechArg z)
    |err x-err y| ≤ 210*|x-y|/(d*(d+2)*(d+4)*(d+6)) := by
  dsimp only
  rw [← actual_angularResidual_eq n hn x,← actual_angularResidual_eq n hn y]
  let _ := ActualSphereAngle.angleLaw_probability n
  have h := integrated_angularResidual_lipschitz (ActualSphereAngle.angleLaw n)
    (ActualSphereAngle.ae_angleLaw_le_one n) x y
  rw [ActualSphereAngle.angleLaw_eighth hn] at h
  convert h using 1
  ring

#print axioms integrated_angularResidual_lipschitz
#print axioms actual_angularResidual_eq
#print axioms actual_angular_mean_cubic_residual_lipschitz

end VarianceAngularDerivative
