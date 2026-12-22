/- SPDX-License-Identifier: MIT -/
import ShellThirdVarianceAlgebra
import ShellActualLinearRate
import ShellVarianceBorelOptimal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
namespace VarianceRadialError
open ShellHighDimScalar ShellVarianceThird

def actualHighDimThirdCoefficient (u : ℝ) : ℝ :=
  unscaledThirdCoeff (∫ v in u..u+1,relativeLog u v)
    (∫ v in u..u+1,relativeLog u v^2)
    (∫ v in u..u+1,relativeLog u v^3) (Real.log (u+1))

private def closeThird (u : ℝ) : ℝ :=
  let l := Real.log ((u+1)/u)
  let j := 1-u*l
  let k := 2-2*u*l-u*l^2
  let m := 3*k-u*l^3
  unscaledThirdCoeff j k m (Real.log (u+1))

theorem actualHighDimThirdCoefficient_closed {u : ℝ} (hu : 0<u) :
    actualHighDimThirdCoefficient u=closeThird u := by
  have h3 := relativeLog_moment_rec hu 2
  norm_num at h3
  unfold actualHighDimThirdCoefficient closeThird
  rw [h3,relativeLog_first_closed hu,relativeLog_second_closed hu]
  rfl

private theorem closeThird_contDiffAt {u : ℝ} (hu : 0<u) :
    ContDiffAt ℝ 1 closeThird u := by
  unfold closeThird unscaledThirdCoeff varianceThirdCoeff varianceSecondCoeff
  dsimp only
  fun_prop (disch := positivity)

theorem actualHighDimThirdCoefficient_local_lipschitz {u : ℝ} (hu : 0<u) :
    ∃ B>0, ∃ s ∈ 𝓝 u, ∀ v∈s,
      |actualHighDimThirdCoefficient v-actualHighDimThirdCoefficient u|≤B*|v-u| := by
  obtain ⟨K,s,hs,hLip⟩ := (closeThird_contDiffAt hu).exists_lipschitzOnWith
  refine ⟨(K:ℝ)+1,by positivity,s∩Ioi 0,inter_mem hs (Ioi_mem_nhds hu),?_⟩
  intro v hv
  have huS : u∈s := mem_of_mem_nhds hs
  have hv0 : 0<v := hv.2
  have h := hLip.dist_le_mul v hv.1 u huS
  rw [Real.dist_eq,Real.dist_eq] at h
  rw [actualHighDimThirdCoefficient_closed hv0,actualHighDimThirdCoefficient_closed hu]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith : (K:ℝ)≤(K:ℝ)+1) (abs_nonneg _))

/-- Uniform third-order actual variance expansion on a positive compact
neighborhood of u* implies the same expansion for the actual minimizing
shell values with a fourth-order error. The coefficient perturbation is
controlled by the already verified true optimal parameter rate. -/
theorem shell_minimizer_third_value_of_expansion (u : ℕ → ℝ) {r K : ℝ}
    (hr : 0<r) (hroot : zcoth r=3/2) (hK : 0<K)
    (hmin : ∀ᶠ n in atTop, 0≤u n ∧ ∀ v≥0, actualShellVariance n (u n)≤actualShellVariance n v)
    (hExp : ∀ᶠ n in atTop, ∀ v∈Icc (volumeParameter r/2) (2*volumeParameter r),
      |actualShellVariance n v-(1/(2*((n:ℝ)+1))+actualHighDimCoefficient v/((n:ℝ)+1)^2+
        actualHighDimThirdCoefficient v/((n:ℝ)+1)^3)|≤K/((n:ℝ)+1)^4) :
    ∃ C>0, ∀ᶠ n in atTop,
      |actualShellVariance n (u n)-(1/(2*((n:ℝ)+1))+
        actualHighDimCoefficient (volumeParameter r)/((n:ℝ)+1)^2+
        actualHighDimThirdCoefficient (volumeParameter r)/((n:ℝ)+1)^3)|≤C/((n:ℝ)+1)^4 := by
  let uStar := volumeParameter r
  have huStar : 0<uStar := volumeParameter_pos hr
  have hT : Tendsto u atTop (𝓝 uStar) := shell_minimizer_parameter_tendsto u hr hroot hmin
  have hI : ∀ᶠ n in atTop, u n∈Icc (uStar/2) (2*uStar) :=
    (hT.eventually (Ioo_mem_nhds (by linarith : uStar/2<uStar)
      (by linarith : uStar<2*uStar))).mono (fun _ h => ⟨h.1.le,h.2.le⟩)
  have huI : uStar∈Icc (uStar/2) (2*uStar) := ⟨by linarith,by linarith⟩
  obtain ⟨B,hB,s,hs,hLip⟩ := actualHighDimThirdCoefficient_local_lipschitz huStar
  obtain ⟨A,hA,hRate⟩ := shell_minimizer_volume_parameter_linear_rate u hr hroot hmin
  obtain ⟨_,hOpt⟩ := actualHighDimCoefficient_root_optimum hr hroot
  refine ⟨K+B*A,by positivity,?_⟩
  filter_upwards [hExp,hmin,hI,hT.eventually hs,hRate] with n hE hm hi hloc hrate
  let d : ℝ := (n:ℝ)+1
  have hd : 0<d := by dsimp [d]; positivity
  have hstar := abs_le.mp (hE uStar huI)
  have hactual := abs_le.mp (hE (u n) hi)
  have hopt := (hOpt (u n) hm.1).1
  have hcompare := hm.2 uStar huStar.le
  have hcoef : |actualHighDimThirdCoefficient (u n)-actualHighDimThirdCoefficient uStar|≤B*(A/d) :=
    (hLip (u n) hloc).trans (mul_le_mul_of_nonneg_left hrate hB.le)
  have hcoef' := (abs_le.mp hcoef).1
  have hcoefScaled : -(B*A/d^4) ≤
      (actualHighDimThirdCoefficient (u n)-actualHighDimThirdCoefficient uStar)/d^3 := by
    have h := div_le_div_of_nonneg_right hcoef' (pow_nonneg hd.le 3)
    calc
      _ = (-(B*(A/d)))/d^3 := by field_simp
      _ ≤ _ := h
  have hcSecond : actualHighDimCoefficient uStar/d^2≤actualHighDimCoefficient (u n)/d^2 :=
    div_le_div_of_nonneg_right hopt (sq_nonneg d)
  change |actualShellVariance n (u n)-(1/(2*d)+actualHighDimCoefficient uStar/d^2+
    actualHighDimThirdCoefficient uStar/d^3)|≤(K+B*A)/d^4
  rw [abs_le]
  have h1 : actualShellVariance n (u n) -
    (1/(2*d)+actualHighDimCoefficient uStar/d^2+actualHighDimThirdCoefficient uStar/d^3) =
    (actualShellVariance n (u n)-(1/(2*d)+actualHighDimCoefficient (u n)/d^2+
      actualHighDimThirdCoefficient (u n)/d^3)) +
      (actualHighDimCoefficient (u n)/d^2-actualHighDimCoefficient uStar/d^2)+
      (actualHighDimThirdCoefficient (u n)-actualHighDimThirdCoefficient uStar)/d^3 := by ring
  constructor
  · rw [h1]
    have ha : -(K/d^4)≤actualShellVariance n (u n)-(1/(2*d)+actualHighDimCoefficient (u n)/d^2+
      actualHighDimThirdCoefficient (u n)/d^3) := hactual.1
    rw [add_div]
    linarith only [ha,hcSecond,hcoefScaled]
  · have hB : actualShellVariance n uStar -
      (1/(2*d)+actualHighDimCoefficient uStar/d^2+actualHighDimThirdCoefficient uStar/d^3) ≤ K/d^4 :=
      hstar.2
    rw [add_div]
    have hpos : 0≤B*A/d^4 := by positivity
    linarith only [hB,hcompare,hpos]

#print axioms actualHighDimThirdCoefficient_closed
#print axioms actualHighDimThirdCoefficient_local_lipschitz
#print axioms shell_minimizer_third_value_of_expansion
end VarianceRadialError
