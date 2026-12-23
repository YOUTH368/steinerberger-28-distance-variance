/- SPDX-License-Identifier: MIT -/
import ShellFourthAbstractGlobal
import ShellLogSumFifthResidual
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Set
namespace ShellVarianceFourth

/-- Full fourth-order mean expansion of the abstract angular-radial law,
with fifth-power log-moment envelope. The geometric identification of this
kernel with actual distance is separate. -/
theorem abstract_normalized_mean_fourth
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : ℝ→ℝ) {d : ℝ} (hd : 0<d) (hd1 : 1≤d)
    (hs : ∀ᵐ x ∂μ, |x|≤1) (hn : MeasurePreserving (fun x : ℝ=>-x) μ μ)
    (h₂ : ∫ x,x^2 ∂μ=1/d)
    (h₄ : ∫ x,x^4 ∂μ=3/(d*(d+2)))
    (h₆ : ∫ x,x^6 ∂μ=15/(d*(d+2)*(d+4)))
    (h₈ : ∫ x,x^8 ∂μ=105/(d*(d+2)*(d+4)*(d+6)))
    (h₁₀ : ∫ x,x^10 ∂μ=945/(d*(d+2)*(d+4)*(d+6)*(d+8)))
    (hL : ∀ᵐ x ∂ν, 0≤L x)
    (hI : ∀ k : ℕ, Integrable (fun x=>L x^k) ν)
    (hJ : ∀ k : ℕ, (∫ x,L x^k ∂ν)≤(k.factorial:ℝ))
    (hF : Integrable (fun p : ℝ×ℝ=>abstractKernel μ ((1/d)*L p.1) ((1/d)*L p.2)) (ν.prod ν)) :
    let t := 1/d
    let j := fun k : ℕ=>∫ v,L v^k ∂ν
    |(∫ p : ℝ×ℝ,abstractKernel μ (t*L p.1) (t*L p.2) ∂ν.prod ν)-
      (1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
        t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024)+
        t^4*mean4 (j 1) (j 2) (j 3) (j 4))|≤1160*1631*t^5 := by
  dsimp only
  let t := 1/d
  let F (p : ℝ×ℝ) := abstractKernel μ (t*L p.1) (t*L p.2)
  let T (p : ℝ×ℝ) := genericPoly4 t (-(t*L p.1+t*L p.2)/2) (t*L p.2-t*L p.1)
  have ht : 0≤t := by dsimp [t]; positivity
  obtain ⟨hT,hTv⟩ := generic_fourth_polynomial ν L hI t
  have hTk : Integrable T (ν.prod ν) := hT
  have hL1 : ∀ᵐ p : ℝ×ℝ ∂ν.prod ν, 0≤L p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=ν) (ν:=ν)).tendsto_ae.eventually hL
  have hL2 : ∀ᵐ p : ℝ×ℝ ∂ν.prod ν, 0≤L p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=ν) (ν:=ν)).tendsto_ae.eventually hL
  have hPt : ∀ᵐ p ∂ν.prod ν, |F p-T p|≤1160*(1+L p.1+L p.2)^5*t^5 := by
    filter_upwards [hL1,hL2] with p hp hq
    let B := 1+L p.1+L p.2
    have hB : 1≤B := by dsimp [B]; linarith
    have ha : 0≤t*L p.1 := mul_nonneg ht hp
    have hb : 0≤t*L p.2 := mul_nonneg ht hq
    have haB : t*L p.1≤B*t := by dsimp [B]; nlinarith only [mul_nonneg ht hq,ht]
    have hbB : t*L p.2≤B*t := by dsimp [B]; nlinarith only [mul_nonneg ht hp,ht]
    exact abstract_kernel_fourth_global μ hd hd1 hB ha hb haB hbB hs hn h₂ h₄ h₆ h₈ h₁₀
  have h := generic_fifth_residual_bound_factorial ν L hL hI hJ F T hF hTk
    (show (0:ℝ)≤1160 by norm_num) ht hPt
  change |(∫ p,F p ∂ν.prod ν)-(∫ p,T p ∂ν.prod ν)|≤_ at h
  change (∫ p,T p ∂ν.prod ν)=_ at hTv
  rw [hTv] at h
  exact h

#print axioms abstract_normalized_mean_fourth
end ShellVarianceFourth
