/- SPDX-License-Identifier: MIT -/
import ShellNormalizedSecondTaylor
import ShellMeanProduct
set_option warningAsError true
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
open ShellMeanAngular ShellMeanProduct
namespace VarianceRadialError

theorem contrast_eq_exp_ratio_sq (a b : ℝ) :
    contrast a b = (2*Real.exp (-a)*Real.exp (-b) /
      ((Real.exp (-a))^2+(Real.exp (-b))^2))^2 := by
  have ha : Real.exp (-(2*a)) = (Real.exp (-a))^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hb : Real.exp (-(2*b)) = (Real.exp (-b))^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  unfold contrast
  rw [ha,hb, div_pow]
  ring

theorem cubicFactor_recip_eq {d B : ℝ} (hd : 0 < d) :
    cubicFactor (1/d) (B^2) = cubic d B := by
  unfold cubicFactor cubic
  have hd2 : 0 < d+2 := by linarith
  have hd4 : 0 < d+4 := by linarith
  have h₁ : 1+2*(1/d) ≠ 0 := by positivity
  have h₂ : 1+4*(1/d) ≠ 0 := by positivity
  field_simp [hd.ne', hd2.ne', hd4.ne', h₁,h₂]

theorem shellApprox_normalized_eq_product {n : ℕ} {u v w : ℝ} (hu : 0 ≤ u)
    (hv : 0 < v) (hw : 0 < w) (huv : u ≤ v) :
    let d : ℝ := (n:ℝ)+1
    let t := 1/d
    let L := relativeLog u v
    let M := relativeLog u w
    shellApprox n u (v,w) / (Real.sqrt 2 * radius n (u+1)) =
        Real.sqrt ((Real.exp (-(2*(t*L)))+Real.exp (-(2*(t*M))))/2) *
          cubicFactor t (contrast (t*L) (t*M)) := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let L := relativeLog u v
  let M := relativeLog u w
  let R := radius n (u+1)
  let a := Real.exp (-(t*L))
  let b := Real.exp (-(t*M))
  let B := 2*a*b/(a^2+b^2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hR : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hlog : shellApprox n u (v,w) = R*Real.sqrt (a^2+b^2)*cubic d B := by
    have he := shellApprox_eq_relativeLog (n := n) hu hv hw huv
    dsimp only at he
    have hL : -relativeLog u v/d = -(t*L) := by dsimp [t,L]; ring
    have hM : -relativeLog u w/d = -(t*M) := by dsimp [t,M]; ring
    rw [hL,hM] at he
    rw [← ratio_exp_eq_inv_cosh] at he
    exact he
  have hc : contrast (t*L) (t*M) = B^2 := contrast_eq_exp_ratio_sq _ _
  have hA : Real.exp (-(2*(t*L))) = a^2 := by
    dsimp [a]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hB : Real.exp (-(2*(t*M))) = b^2 := by
    dsimp [b]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  change shellApprox n u (v,w)/(Real.sqrt 2*R) = _
  rw [hlog, hc, show cubicFactor t (B^2) = cubic d B from cubicFactor_recip_eq hd, hA,hB, Real.sqrt_div (by positivity : 0 ≤ a^2+b^2)]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  field_simp [hR.ne', hs.ne']

theorem shellApprox_normalized_taylor {n : ℕ} {u v w : ℝ} (hu : 0 ≤ u)
    (hv : v ∈ Icc u (u+1)) (hw : w ∈ Icc u (u+1)) (hv0 : 0 < v) (hw0 : 0 < w) :
    let t : ℝ := 1/((n:ℝ)+1)
    let L := relativeLog u v
    let M := relativeLog u w
    |shellApprox n u (v,w)/(Real.sqrt 2*radius n (u+1)) -
      (1-t*(L+M)/2-t/8+t^2*((L^2+M^2)/2-(L+M)^2/8+(L+M)/16-15/128))|
    ≤ t^3*(2+3*(L+M)^2+2*(L+M)^3) := by
  dsimp only
  rw [shellApprox_normalized_eq_product hu hv0 hw0 hv.1]
  exact normalized_cubic_mean_remainder _ _ _ (by positivity)
    ((div_le_one (by positivity)).mpr (by exact le_add_of_nonneg_left (Nat.cast_nonneg n)))
    (relativeLog_nonneg hu hv) (relativeLog_nonneg hu hw)

#print axioms shellApprox_normalized_eq_product
#print axioms shellApprox_normalized_taylor
end VarianceRadialError
