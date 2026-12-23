/- SPDX-License-Identifier: MIT -/
import ShellFourthMeanGeneric
import ShellFourthRadialTaylor
import ShellFourthAngularTaylor
import AngularQuarticMoments
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Set ShellMeanThird
namespace ShellVarianceFourth

def sechGeneric (y : ℝ) : ℝ := (Real.cosh y)⁻¹

private theorem sechGeneric_bound (y : ℝ) : 0<sechGeneric y ∧ sechGeneric y≤1 := by
  unfold sechGeneric
  have hc : 0<Real.cosh y := Real.cosh_pos y
  exact ⟨inv_pos.mpr hc,(inv_le_one₀ hc).mpr (Real.one_le_cosh y)⟩

theorem radial_angular4_truncation {q t x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ht : |t| ≤ q) (hx : |x| ≤ q) (hy : |y| ≤ q) :
    |radialPoly4 x y*angularPoly4 t y-genericPoly4 t x y| ≤ q^5 := by
  have h0 := monomial5_bound hq0 hq1 ht hx hy 4 4 0 (by decide)
  have h1 := monomial5_bound hq0 hq1 ht hx hy 4 3 0 (by decide)
  have h2 := monomial5_bound hq0 hq1 ht hx hy 4 2 2 (by decide)
  have h3 := monomial5_bound hq0 hq1 ht hx hy 4 2 0 (by decide)
  have h4 := monomial5_bound hq0 hq1 ht hx hy 4 1 2 (by decide)
  have h5 := monomial5_bound hq0 hq1 ht hx hy 4 1 0 (by decide)
  have h6 := monomial5_bound hq0 hq1 ht hx hy 4 0 4 (by decide)
  have h7 := monomial5_bound hq0 hq1 ht hx hy 4 0 2 (by decide)
  have h8 := monomial5_bound hq0 hq1 ht hx hy 3 4 0 (by decide)
  have h9 := monomial5_bound hq0 hq1 ht hx hy 3 3 0 (by decide)
  have h10 := monomial5_bound hq0 hq1 ht hx hy 3 2 2 (by decide)
  have h11 := monomial5_bound hq0 hq1 ht hx hy 3 2 0 (by decide)
  have h12 := monomial5_bound hq0 hq1 ht hx hy 3 1 2 (by decide)
  have h13 := monomial5_bound hq0 hq1 ht hx hy 3 0 4 (by decide)
  have h14 := monomial5_bound hq0 hq1 ht hx hy 3 0 2 (by decide)
  have h15 := monomial5_bound hq0 hq1 ht hx hy 2 4 2 (by decide)
  have h16 := monomial5_bound hq0 hq1 ht hx hy 2 4 0 (by decide)
  have h17 := monomial5_bound hq0 hq1 ht hx hy 2 3 2 (by decide)
  have h18 := monomial5_bound hq0 hq1 ht hx hy 2 3 0 (by decide)
  have h19 := monomial5_bound hq0 hq1 ht hx hy 2 2 4 (by decide)
  have h20 := monomial5_bound hq0 hq1 ht hx hy 2 2 2 (by decide)
  have h21 := monomial5_bound hq0 hq1 ht hx hy 2 1 4 (by decide)
  have h22 := monomial5_bound hq0 hq1 ht hx hy 2 1 2 (by decide)
  have h23 := monomial5_bound hq0 hq1 ht hx hy 2 0 6 (by decide)
  have h24 := monomial5_bound hq0 hq1 ht hx hy 2 0 4 (by decide)
  have h25 := monomial5_bound hq0 hq1 ht hx hy 1 4 2 (by decide)
  have h26 := monomial5_bound hq0 hq1 ht hx hy 1 4 0 (by decide)
  have h27 := monomial5_bound hq0 hq1 ht hx hy 1 3 2 (by decide)
  have h28 := monomial5_bound hq0 hq1 ht hx hy 1 2 4 (by decide)
  have h29 := monomial5_bound hq0 hq1 ht hx hy 1 2 2 (by decide)
  have h30 := monomial5_bound hq0 hq1 ht hx hy 1 1 4 (by decide)
  have h31 := monomial5_bound hq0 hq1 ht hx hy 1 0 6 (by decide)
  have h32 := monomial5_bound hq0 hq1 ht hx hy 1 0 4 (by decide)
  rw [show radialPoly4 x y*angularPoly4 t y-genericPoly4 t x y=
      (25/262144:ℝ)*(t^4*x^4*y^0)+
      (25/65536:ℝ)*(t^4*x^3*y^0)+
      (75/262144:ℝ)*(t^4*x^2*y^2)+
      (75/65536:ℝ)*(t^4*x^2*y^0)+
      (75/131072:ℝ)*(t^4*x^1*y^2)+
      (75/32768:ℝ)*(t^4*x^1*y^0)+
      (-25/1048576:ℝ)*(t^4*x^0*y^4)+
      (75/131072:ℝ)*(t^4*x^0*y^2)+
      (-25/8192:ℝ)*(t^3*x^4*y^0)+
      (-25/2048:ℝ)*(t^3*x^3*y^0)+
      (-75/8192:ℝ)*(t^3*x^2*y^2)+
      (-75/2048:ℝ)*(t^3*x^2*y^0)+
      (-75/4096:ℝ)*(t^3*x^1*y^2)+
      (25/32768:ℝ)*(t^3*x^0*y^4)+
      (-75/4096:ℝ)*(t^3*x^0*y^2)+
      (5/512:ℝ)*(t^2*x^4*y^2)+
      (-5/1024:ℝ)*(t^2*x^4*y^0)+
      (5/128:ℝ)*(t^2*x^3*y^2)+
      (-5/256:ℝ)*(t^2*x^3*y^0)+
      (15/512:ℝ)*(t^2*x^2*y^4)+
      (105/1024:ℝ)*(t^2*x^2*y^2)+
      (15/256:ℝ)*(t^2*x^1*y^4)+
      (105/512:ℝ)*(t^2*x^1*y^2)+
      (-5/2048:ℝ)*(t^2*x^0*y^6)+
      (245/4096:ℝ)*(t^2*x^0*y^4)+
      (1/192:ℝ)*(t^1*x^4*y^2)+
      (-1/192:ℝ)*(t^1*x^4*y^0)+
      (1/48:ℝ)*(t^1*x^3*y^2)+
      (1/64:ℝ)*(t^1*x^2*y^4)+
      (3/64:ℝ)*(t^1*x^2*y^2)+
      (1/32:ℝ)*(t^1*x^1*y^4)+
      (-1/768:ℝ)*(t^1*x^0*y^6)+
      (25/768:ℝ)*(t^1*x^0*y^4) by
        unfold radialPoly4 angularPoly4 genericPoly4 kernelFourth
        ring]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h0).1,(abs_le.mp h0).2,(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp h4).1,(abs_le.mp h4).2,(abs_le.mp h5).1,(abs_le.mp h5).2,(abs_le.mp h6).1,(abs_le.mp h6).2,(abs_le.mp h7).1,(abs_le.mp h7).2,(abs_le.mp h8).1,(abs_le.mp h8).2,(abs_le.mp h9).1,(abs_le.mp h9).2,(abs_le.mp h10).1,(abs_le.mp h10).2,(abs_le.mp h11).1,(abs_le.mp h11).2,(abs_le.mp h12).1,(abs_le.mp h12).2,(abs_le.mp h13).1,(abs_le.mp h13).2,(abs_le.mp h14).1,(abs_le.mp h14).2,(abs_le.mp h15).1,(abs_le.mp h15).2,(abs_le.mp h16).1,(abs_le.mp h16).2,(abs_le.mp h17).1,(abs_le.mp h17).2,(abs_le.mp h18).1,(abs_le.mp h18).2,(abs_le.mp h19).1,(abs_le.mp h19).2,(abs_le.mp h20).1,(abs_le.mp h20).2,(abs_le.mp h21).1,(abs_le.mp h21).2,(abs_le.mp h22).1,(abs_le.mp h22).2,(abs_le.mp h23).1,(abs_le.mp h23).2,(abs_le.mp h24).1,(abs_le.mp h24).2,(abs_le.mp h25).1,(abs_le.mp h25).2,(abs_le.mp h26).1,(abs_le.mp h26).2,(abs_le.mp h27).1,(abs_le.mp h27).2,(abs_le.mp h28).1,(abs_le.mp h28).2,(abs_le.mp h29).1,(abs_le.mp h29).2,(abs_le.mp h30).1,(abs_le.mp h30).2,(abs_le.mp h31).1,(abs_le.mp h31).2,(abs_le.mp h32).1,(abs_le.mp h32).2,pow_nonneg hq0 5]

private theorem quartic_recip_eq {d B : ℝ} (hd : 0<d) :
    quarticFactor (1/d) (B^2)=
      1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))-
      45045*B^8/(32768*(d*(d+2)*(d+4)*(d+6))) := by
  unfold quarticFactor
  have hd2 : 0<d+2 := by linarith
  have hd4 : 0<d+4 := by linarith
  have hd6 : 0<d+6 := by linarith
  have h₁ : 1+2*(1/d)≠0 := by positivity
  have h₂ : 1+4*(1/d)≠0 := by positivity
  have h₃ : 1+6*(1/d)≠0 := by positivity
  field_simp [hd.ne',hd2.ne',hd4.ne',hd6.ne',h₁,h₂,h₃]

/-- Abstract angle law quartic approximation, with the exact spherical even moments. -/
theorem abstract_angular_quartic_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {d : ℝ} (hd : 0<d) (y : ℝ)
    (hs : ∀ᵐ x ∂μ, |x|≤1)
    (hn : MeasurePreserving (fun x : ℝ=>-x) μ μ)
    (h₂ : ∫ x,x^2 ∂μ=1/d)
    (h₄ : ∫ x,x^4 ∂μ=3/(d*(d+2)))
    (h₆ : ∫ x,x^6 ∂μ=15/(d*(d+2)*(d+4)))
    (h₈ : ∫ x,x^8 ∂μ=105/(d*(d+2)*(d+4)*(d+6)))
    (h₁₀ : ∫ x,x^10 ∂μ=945/(d*(d+2)*(d+4)*(d+6)*(d+8))) :
    let t := 1/d
    |(∫ c,Real.sqrt (1-sechGeneric y*c) ∂μ)-
      quarticFactor t ((Real.cosh y)⁻¹^2)|≤237*t^5 := by
  dsimp only
  let t := 1/d
  let C := sechGeneric y
  let D := d*(d+2)*(d+4)*(d+6)*(d+8)
  let m := ∫ c,Real.sqrt (1-C*c) ∂μ
  have hD : 0<D := by dsimp [D]; positivity
  have hC0 : 0<C := (sechGeneric_bound y).1
  have hC1 : C ≤ 1 := (sechGeneric_bound y).2
  have hCabs : |C| ≤ 1 := by rwa [abs_of_pos hC0]
  have h := VarianceAngularCubic.angular_quartic_remainder_of_moments μ hCabs hs hn h₂ h₄ h₆ h₈ h₁₀
  dsimp only at h
  have hC10 : C^10 ≤ 1 := by simpa using pow_le_pow_left₀ hC0.le hC1 10
  have hr := quartic_recip_eq (B:=C) hd
  rw [←hr] at h
  change 0 ≤ quarticFactor t (C^2)-m ∧ quarticFactor t (C^2)-m ≤ 945*C^10/(4*D) at h
  have hDd : d^5 ≤ D := by dsimp [D]; nlinarith only [hd,pow_nonneg hd.le 2,pow_nonneg hd.le 3,pow_nonneg hd.le 4]
  change |m-quarticFactor t (C^2)| ≤ 237*t^5
  rw [abs_of_nonpos (by linarith [h.1])]
  calc
    _  ≤  945*C^10/(4*D) := by linarith [h.2]
    _  ≤  945/(4*D) := by gcongr; linarith only [hC10]
    _  ≤  945/(4*d^5) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _  ≤  237*t^5 := by dsimp [t]; field_simp [hd.ne']; norm_num

/-- Abstract normalized kernel small-box quartic Taylor estimate. -/
theorem abstract_kernel_fourth_small (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {d B a b : ℝ} (hd : 0<d) (hd1 : 1≤d)
    (hB : 1≤B) (ha : 0≤a) (hb : 0≤b)
    (haB : a≤B*(1/d)) (hbB : b≤B*(1/d)) (hsmall : B*(1/d)≤1)
    (hs : ∀ᵐ x ∂μ, |x|≤1)
    (hn : MeasurePreserving (fun x : ℝ=>-x) μ μ)
    (h₂ : ∫ x,x^2 ∂μ=1/d)
    (h₄ : ∫ x,x^4 ∂μ=3/(d*(d+2)))
    (h₆ : ∫ x,x^6 ∂μ=15/(d*(d+2)*(d+4)))
    (h₈ : ∫ x,x^8 ∂μ=105/(d*(d+2)*(d+4)*(d+6)))
    (h₁₀ : ∫ x,x^10 ∂μ=945/(d*(d+2)*(d+4)*(d+6)*(d+8))) :
    let t := 1/d
    |Real.sqrt ((Real.exp (-(2*a))+Real.exp (-(2*b)))/2)*
      (∫ c,Real.sqrt (1-sechGeneric (b-a)*c) ∂μ)-
      genericPoly4 t (-(a+b)/2) (b-a)|≤
      (200*B^4+500*B^2+437+23*B^5)*t^5 := by
  dsimp only
  let t := 1/d
  let q := B*t
  let x := -(a+b)/2
  let y := b-a
  let F := Real.exp x*Real.sqrt (Real.cosh y)
  let m := ∫ c,Real.sqrt (1-sechGeneric y*c) ∂μ
  let A := quarticFactor t ((Real.cosh y)⁻¹^2)
  let P := radialPoly4 x y
  let Q := angularPoly4 t y
  have ht : 0≤t := by dsimp [t]; positivity
  have ht1 : t≤1 := by dsimp [t]; exact (div_le_one hd).mpr hd1
  have hB0 : 0≤B := by linarith
  have hq0 : 0≤q := by dsimp [q]; positivity
  have hq1 : q≤1 := hsmall
  have haB : a≤q := haB
  have hbB : b≤q := hbB
  have hx0 : x ≤ 0 := by dsimp [x]; linarith
  have hx : |x| ≤ q := by rw [abs_of_nonpos hx0]; dsimp [x]; linarith
  have hy : |y| ≤ q := by rw [abs_le]; dsimp [y]; constructor <;> linarith
  have htq : |t| ≤ q := by rw [abs_of_nonneg ht]; dsimp [q]; nlinarith only [mul_nonneg ht (sub_nonneg.mpr hB)]
  have hF : |F-P| ≤ 11*q^5 := radial_quartic_error hq0 hq1 hx0 hx hy
  have hA : |A-Q| ≤ (200*B^4+500*B^2+200)*t^5 :=
    angular_quartic_error ht ht1 hB0 (hy.trans hq1) hy
  have hMA : |m-A| ≤ 237*t^5 := abstract_angular_quartic_error μ hd y hs hn h₂ h₄ h₆ h₈ h₁₀
  have hMQ : |m-Q| ≤ (200*B^4+500*B^2+437)*t^5 := by
    rw [show m-Q=(m-A)+(A-Q) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hMA,hA])
  have hFid : Real.sqrt ((Real.exp (-(2*a))+Real.exp (-(2*b)))/2)=F := by
    have he : (Real.exp (-(2*a))+Real.exp (-(2*b)))/2 =
        Real.exp (2*x)*Real.cosh y := by
      rw [Real.cosh_eq]
      have he1 : Real.exp (2*x)*Real.exp y=Real.exp (-(2*a)) := by
        rw [←Real.exp_add]
        congr 1
        dsimp [x,y]; ring
      have he2 : Real.exp (2*x)*Real.exp (-y)=Real.exp (-(2*b)) := by
        rw [←Real.exp_add]
        congr 1
        dsimp [x,y]; ring
      linarith only [he1,he2]
    rw [he,Real.sqrt_mul (Real.exp_pos _).le,
      show Real.exp (2*x)=(Real.exp x)^2 by rw [pow_two,←Real.exp_add]; congr 1; ring,
      Real.sqrt_sq_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hF1 : F ≤ 1 := by
    rw [←hFid,Real.sqrt_le_iff]
    have hEa : Real.exp (-(2*a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hEb : Real.exp (-(2*b)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    constructor <;> linarith
  have hQ : |Q| ≤ 2 := by
    have ht2 : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 2
    have ht3 : t^3 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 3
    have ht4 : t^4 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 4
    have hy2 : y^2 ≤ 1 := by rw [←sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg y) (hy.trans hq1) 2
    rw [abs_le]
    dsimp [Q,angularPoly4]
    have hty : 0 ≤ t*y^2 := by positivity
    have hty' : t*y^2 ≤ 1 := by nlinarith only [mul_le_mul ht1 hy2 (sq_nonneg y) (by norm_num : 0 ≤ (1:ℝ))]
    have ht2y : 0 ≤ t^2*y^2 := by positivity
    have ht2y' : t^2*y^2 ≤ 1 := by nlinarith only [mul_le_mul ht2 hy2 (sq_nonneg y) (by norm_num : 0 ≤ (1:ℝ))]
    constructor <;> linarith [pow_nonneg ht 2,pow_nonneg ht 3,pow_nonneg ht 4]
  have hMul : |F*m-P*Q| ≤ (200*B^4+500*B^2+437)*t^5+22*q^5 := by
    rw [show F*m-P*Q=F*(m-Q)+Q*(F-P) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul F (m-Q),abs_mul Q (F-P),abs_of_nonneg hF0]
    have h1 := mul_le_mul hF1 hMQ (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ))
    have h2 := mul_le_mul hQ hF (abs_nonneg _) (by norm_num : 0 ≤ (2:ℝ))
    linarith only [h1,h2]
  change |Real.sqrt ((Real.exp (-(2*a))+Real.exp (-(2*b)))/2)*m-genericPoly4 t x y|≤_
  rw [hFid]
  have hh := abs_add_le (F*m-P*Q) (P*Q-genericPoly4 t x y)
  rw [show F*m-P*Q+(P*Q-genericPoly4 t x y)=F*m-genericPoly4 t x y by ring] at hh
  have htrunc : |P*Q-genericPoly4 t x y| ≤ q^5 := radial_angular4_truncation hq0 hq1 htq hx hy
  have hq5 : q^5=B^5*t^5 := by dsimp [q]; ring
  nlinarith only [hh,hMul,htrunc,hq5]

#print axioms radial_angular4_truncation
#print axioms abstract_angular_quartic_error
#print axioms abstract_kernel_fourth_small
end ShellVarianceFourth
