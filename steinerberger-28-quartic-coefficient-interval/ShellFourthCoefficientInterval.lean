/- SPDX-License-Identifier: MIT -/
import ShellFourthRootLogInterval
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace ShellHighDimScalar

/-- Certified, deliberately modest rational intervals for the closed
second, third and optimized fourth coefficients. This is solely the
scalar coefficient enclosure, not the geometric asymptotic theorem. -/
theorem optimized_coefficients_interval {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    let H := Real.log (2*Real.sinh r)
    let A := (9-4*r^2)*(4*r^2-3)/(8*r^2)
    let B := (3/2-r)*(r^2+3*r/2-43/8-129/(16*r))
    let C2 := r^2-H-5/16
    let C3 := H^2-2*H*r^2+5*H/8-15*r^2/4+455/64
    let C4 := -(B^2)/(2*A)-(2/3)*H^3+(2*r^2-5/8)*H^2+
      (15*r^2/2-455/32)*H+11*r^4/24+289*r^2/32-16363/1024
    (135/1000:ℝ)<C2 ∧ C2<139/1000 ∧
      -(912/1000:ℝ)<C3 ∧ C3< -(895/1000) ∧
      -(143/100:ℝ)<C4 ∧ C4< -(134/100) := by
  dsimp only
  let H := Real.log (2*Real.sinh r)
  obtain ⟨hrL,hrU⟩ := zcoth_root_interval hr hroot
  obtain ⟨hHL,hHU⟩ := root_log_interval hr hroot
  change (1208/1000:ℝ)<H at hHL
  change H<121/100 at hHU
  have hHp : 0<H := by linarith
  have hr2L : (6439/5000:ℝ)^2≤r^2 := pow_le_pow_left₀ (by norm_num) hrL.le 2
  have hr2U : r^2≤(12879/10000:ℝ)^2 := pow_le_pow_left₀ hr.le hrU.le 2
  have hr4L : (6439/5000:ℝ)^4≤r^4 := pow_le_pow_left₀ (by norm_num) hrL.le 4
  have hr4U : r^4≤(12879/10000:ℝ)^4 := pow_le_pow_left₀ hr.le hrU.le 4
  have hH2L : (1208/1000:ℝ)^2≤H^2 := pow_le_pow_left₀ (by norm_num) hHL.le 2
  have hH2U : H^2≤(121/100:ℝ)^2 := pow_le_pow_left₀ hHp.le hHU.le 2
  have hH3L : (1208/1000:ℝ)^3≤H^3 := pow_le_pow_left₀ (by norm_num) hHL.le 3
  have hH3U : H^3≤(121/100:ℝ)^3 := pow_le_pow_left₀ hHp.le hHU.le 3
  have hHRL := mul_le_mul hHL.le hr2L (by norm_num : 0≤(6439/5000:ℝ)^2) hHp.le
  have hHRU := mul_le_mul hHU.le hr2U (sq_nonneg r) (by norm_num : 0≤(121/100:ℝ))
  have hC2L : (135/1000:ℝ)<r^2-H-5/16 := by nlinarith only [hr2L,hHU]
  have hC2U : r^2-H-5/16<139/1000 := by nlinarith only [hr2U,hHL]
  have hC3L : -(912/1000:ℝ)<H^2-2*H*r^2+5*H/8-15*r^2/4+455/64 := by
    nlinarith only [hH2L,hHRU,hHL,hr2U]
  have hC3U : H^2-2*H*r^2+5*H/8-15*r^2/4+455/64< -(895/1000) := by
    nlinarith only [hH2U,hHRL,hHU,hr2L]
  have hP2L := mul_le_mul (show 2*(6439/5000:ℝ)^2-5/8≤2*r^2-5/8 by linarith)
    hH2L (by norm_num : 0≤(1208/1000:ℝ)^2) (show 0≤2*r^2-5/8 by nlinarith only [hr2L])
  have hP2U := mul_le_mul (show 2*r^2-5/8≤2*(12879/10000:ℝ)^2-5/8 by linarith)
    hH2U (sq_nonneg H) (by norm_num : 0≤2*(12879/10000:ℝ)^2-5/8)
  have hP3L := mul_le_mul (show 455/32-15*(12879/10000:ℝ)^2/2≤455/32-15*r^2/2 by linarith)
    hHL.le (by norm_num : 0≤(1208/1000:ℝ)) (show 0≤455/32-15*r^2/2 by nlinarith only [hr2U])
  have hP3U := mul_le_mul (show 455/32-15*r^2/2≤455/32-15*(6439/5000:ℝ)^2/2 by linarith)
    hHU.le hHp.le (by norm_num : 0≤455/32-15*(6439/5000:ℝ)^2/2)
  let C := -(2/3)*H^3+(2*r^2-5/8)*H^2+(15*r^2/2-455/32)*H+11*r^4/24+289*r^2/32-16363/1024
  have hCL : (84/100:ℝ)<C := by dsimp [C]; nlinarith only [hH3U,hP2L,hP3U,hr4L,hr2L]
  have hCU : C<(89/100:ℝ) := by dsimp [C]; nlinarith only [hH3L,hP2U,hP3L,hr4U,hr2U]
  let A := (9-4*r^2)*(4*r^2-3)/(8*r^2)
  have hAP : 0<8*r^2 := by positivity
  have hANL := mul_le_mul (show 9-4*(12879/10000:ℝ)^2≤9-4*r^2 by linarith)
    (show 4*(6439/5000:ℝ)^2-3≤4*r^2-3 by linarith)
    (by norm_num : 0≤4*(6439/5000:ℝ)^2-3)
    (show 0≤9-4*r^2 by nlinarith only [hr2U])
  have hANU := mul_le_mul (show 9-4*r^2≤9-4*(6439/5000:ℝ)^2 by linarith)
    (show 4*r^2-3≤4*(12879/10000:ℝ)^2-3 by linarith)
    (show 0≤4*r^2-3 by nlinarith only [hr2L])
    (by norm_num : 0≤9-4*(6439/5000:ℝ)^2)
  have hAL : (647/1000:ℝ)≤A := by
    dsimp [A]; apply (le_div_iff₀ hAP).mpr
    nlinarith only [hANL,hr2U]
  have hAU : A≤649/1000 := by
    dsimp [A]; apply (div_le_iff₀ hAP).mpr
    nlinarith only [hANU,hr2L]
  have hApos : 0<A := by linarith
  have hiL := one_div_le_one_div_of_le hr hrU.le
  have hiU := one_div_le_one_div_of_le (show 0<(6439/5000:ℝ) by norm_num) hrL.le
  let D := 43/8+129/(16*r)-r^2-3*r/2
  have hDL : 43/8+129/(16*(12879/10000:ℝ))-(12879/10000)^2-3*(12879/10000)/2≤D := by
    dsimp [D]
    rw [show 129/(16*r)=(129/16)*(1/r) by ring]
    nlinarith only [hiL,hr2U,hrU]
  have hDU : D≤43/8+129/(16*(6439/5000:ℝ))-(6439/5000)^2-3*(6439/5000)/2 := by
    dsimp [D]
    rw [show 129/(16*r)=(129/16)*(1/r) by ring]
    nlinarith only [hiU,hr2L,hrL]
  have hDpos : 0≤D := by linarith
  let W := (3/2-r)*D
  have hWL' := mul_le_mul (show 3/2-(12879/10000:ℝ)≤3/2-r by linarith)
    hDL (by norm_num) (show 0≤3/2-r by linarith)
  have hWU' := mul_le_mul (show 3/2-r≤3/2-(6439/5000:ℝ) by linarith)
    hDU hDpos (by norm_num)
  have hWL : (1705/1000:ℝ)≤W := by dsimp [W]; linarith only [hWL']
  have hWU : W≤1709/1000 := by dsimp [W]; linarith only [hWU']
  have hWL2 := pow_le_pow_left₀ (show 0≤(1705/1000:ℝ) by norm_num) hWL 2
  have hWU2 := pow_le_pow_left₀ (show 0≤W by linarith) hWU 2
  have hGL : (223/100:ℝ)≤W^2/(2*A) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hWL2,hAU]
  have hGU : W^2/(2*A)≤227/100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hWU2,hAL]
  have hB : (3/2-r)*(r^2+3*r/2-43/8-129/(16*r))= -W := by dsimp [W,D]; ring
  refine ⟨hC2L,hC2U,hC3L,hC3U,?_,?_⟩
  · change -(143/100:ℝ) < -((3/2-r)*(r^2+3*r/2-43/8-129/(16*r)))^2/(2*A)
      -(2/3)*H^3+(2*r^2-5/8)*H^2+(15*r^2/2-455/32)*H+11*r^4/24+289*r^2/32-16363/1024
    rw [hB,neg_sq,neg_div]
    dsimp [C] at hCL
    linarith only [hCL,hGU]
  · change -((3/2-r)*(r^2+3*r/2-43/8-129/(16*r)))^2/(2*A)
      -(2/3)*H^3+(2*r^2-5/8)*H^2+(15*r^2/2-455/32)*H+11*r^4/24+289*r^2/32-16363/1024< -(134/100)
    rw [hB,neg_sq,neg_div]
    dsimp [C] at hCU
    linarith only [hCU,hGL]

#print axioms optimized_coefficients_interval
end ShellHighDimScalar
