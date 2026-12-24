/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
namespace OutwardTopGraph

/-- Pure quantitative separation of a second apex's normalized
coordinates from the calibrated limiting profile when its unit-axis
separation is between ε√h and 8√h. -/
theorem near_second_apex_scalar_gap
    {h δ ε u z T r debt:ℝ} (hh:0<h) (hhsmall:h≤1/64)
    (hε:0<ε) (hδ:0≤δ) (hδhi:δ≤8*Real.sqrt h) (hδlo:ε*Real.sqrt h≤δ)
    (hu:0≤u) (hT:0<T) (hTle:T≤2)
    (hrlo:1≤r) (hrhi:r≤1+h) (hdebt:0≤debt) (hdebthi:debt≤1/2)
    (hZ:z=1-debt-r*δ^2/(2*h))
    (hU:u^2=r^2*(δ^2/h)*(1-δ^2/4))
    (hEnergy:1-debt-h*z^2/2≤z+u^2/2) :
    u≤16 ∧
    min (ε/4) 1-debt-2048*h ≤
      z-(if u≤T then 1-((1+T^2/2)/T)*u else -u^2/2) := by
  have hs := Real.sqrt_nonneg h
  have hδ2 : δ^2≤64*h := by
    have h := pow_le_pow_left₀ hδ hδhi 2
    rw [mul_pow,Real.sq_sqrt hh.le] at h
    nlinarith only [h]
  have hδ2lo : ε^2*h≤δ^2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hε.le hs) hδlo 2
    rwa [mul_pow,Real.sq_sqrt hh.le] at h
  have hδ1 : δ^2≤1 := by linarith only [hδ2,hhsmall]
  have hq0 : 0≤δ^2/h := by positivity
  have hqhi : δ^2/h≤64 := (div_le_iff₀ hh).2 (by linarith only [hδ2])
  have hqlo : ε^2≤δ^2/h := (le_div_iff₀ hh).2 hδ2lo
  have hfac : 3/4≤1-δ^2/4 := by linarith
  have hfac0 : 0≤1-δ^2/4 := by linarith
  have hfac1 : 1-δ^2/4≤1 := by nlinarith
  have hhSq : r^2≤4 := by
    have H : r≤2 := by linarith
    simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (by linarith : 0≤r) H 2
  have hhSq0 : 1≤r^2 := by nlinarith [sq_nonneg (r-1)]
  have huhi : u^2≤256 := by
    rw [hU]
    calc
      _ ≤ 4*(δ^2/h)*(1-δ^2/4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhSq hq0) hfac0
      _ ≤ 4*64*(1-δ^2/4) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqhi (by norm_num)) hfac0
      _ ≤ _ := by linarith
  have huHi : u≤16 := by nlinarith
  have hulo : (ε/2)^2≤u^2 := by
    rw [hU]
    calc
      _ ≤ ε^2*(3/4) := by nlinarith
      _ ≤ (δ^2/h)*(1-δ^2/4) :=
        mul_le_mul hqlo hfac (by norm_num) hq0
      _ = 1*(δ^2/h)*(1-δ^2/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhSq0 hq0) hfac0
  have huLo : ε/2≤u := (sq_le_sq₀ (by positivity) hu).1 hulo
  have hZeq : z=1-debt-r*(δ^2/h)/2 := by rw [hZ]; ring
  have hzhi : z≤1 := by
    rw [hZeq]
    have H : 0≤r*(δ^2/h) := by positivity
    linarith
  have hzlo : -64≤z := by
    rw [hZeq]
    have H := mul_le_mul (show r≤2 by linarith) hqhi hq0 (by norm_num : (0:ℝ)≤2)
    linarith
  have hzsq : z^2≤4096 := by
    have hzabs : |z|≤64 := abs_le.mpr ⟨by linarith,by linarith⟩
    have H := pow_le_pow_left₀ (abs_nonneg _) hzabs 2
    rw [sq_abs] at H
    norm_num at H
    exact H
  have hEnergyLo : 1-debt-2048*h≤z+u^2/2 := by
    have H := mul_le_mul_of_nonneg_left hzsq hh.le
    nlinarith only [hEnergy,H,hh.le]
  refine ⟨huHi,?_⟩
  by_cases hUT:u≤T
  · rw [if_pos hUT]
    have hInv : (1:ℝ)/2≤1/T := (le_div_iff₀ hT).2 (by linarith)
    have hSlope : (1+T^2/2)/T-u/2≥1/2 := by
      have H : (1+T^2/2)/T=1/T+T/2 := by field_simp
      rw [H]
      linarith
    have H := mul_le_mul hSlope huLo (by positivity) (by linarith : 0≤(1+T^2/2)/T-u/2)
    have hmin := min_le_left (ε/4) (1:ℝ)
    nlinarith only [H,hEnergyLo,hmin]
  · rw [if_neg hUT]
    have hmin := min_le_right (ε/4) (1:ℝ)
    linarith only [hEnergyLo,hmin]

end OutwardTopGraph
#print axioms OutwardTopGraph.near_second_apex_scalar_gap
