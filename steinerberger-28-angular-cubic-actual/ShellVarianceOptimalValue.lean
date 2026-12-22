/- SPDX-License-Identifier: MIT -/
import ShellVarianceScaleTaylor
import ShellHighDimCoefficientContinuity
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
noncomputable section
open Set
namespace VarianceRadialError

/-- Infimum of the actual fixed unit-volume-coordinate shell variances.
The parameter u≥0 includes the solid ball u=0. -/
def shellVarianceInf (n : ℕ) : ℝ :=
  sInf (actualShellVariance n '' Ici 0)

theorem shell_variance_inf_taylor {n : ℕ} (hn : 1440 ≤ n+1)
    {uStar : ℝ} (huStar : 0 ≤ uStar)
    (hopt : ∀ v ≥ 0, actualHighDimCoefficient uStar ≤ actualHighDimCoefficient v) :
    let t : ℝ := 1/((n:ℝ)+1)
    |shellVarianceInf n - (t/2+t^2*actualHighDimCoefficient uStar)| ≤ 5000*t^3 := by
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  let c := actualHighDimCoefficient uStar
  let target := t/2+t^2*c
  have hcl : Real.log (uStar+1) ≤ 10 := by
    have hl := actualHighDimCoefficient_lower huStar
    have hu := hopt 0 (by norm_num)
    rw [actualHighDimCoefficient_ball] at hu
    linarith only [hl,hu]
  have hstar : |actualShellVariance n uStar-target| ≤ 5000*t^3 :=
    shell_unnormalized_variance_taylor_compact hn huStar hcl
  have hball : |actualShellVariance n 0-(t/2+t^2*actualHighDimCoefficient 0)| ≤ 5000*t^3 :=
    shell_unnormalized_variance_taylor_compact hn (by norm_num : (0:ℝ) ≤ 0) (by norm_num)
  have hlo : ∀ v ≥ 0, target-5000*t^3 ≤ actualShellVariance n v := by
    intro v hv
    by_cases H : actualShellVariance n v ≤ actualShellVariance n 0
    · have hlog := shell_competitive_log_bound hn hv H
      have hh := (abs_le.mp (shell_unnormalized_variance_taylor_compact hn hv hlog)).1
      have hm := mul_le_mul_of_nonneg_left (hopt v hv) (sq_nonneg t)
      dsimp [target,c]
      linarith only [hh,hm]
    · have h := (abs_le.mp hball).1
      have hm := mul_le_mul_of_nonneg_left (hopt 0 (by norm_num)) (sq_nonneg t)
      dsimp [target,c]
      linarith only [h,hm,le_of_lt (lt_of_not_ge H)]
  have hne : Set.Nonempty (actualShellVariance n '' Ici 0) := ⟨actualShellVariance n uStar, ⟨uStar,huStar,rfl⟩⟩
  have hBd : BddBelow (actualShellVariance n '' Ici 0) :=
    ⟨target-5000*t^3,fun w hw => by obtain ⟨v,hv,rfl⟩ := hw; exact hlo v hv⟩
  have hlow : target-5000*t^3 ≤ shellVarianceInf n := by
    apply le_csInf hne
    intro w hw
    obtain ⟨v,hv,rfl⟩ := hw
    exact hlo v hv
  have hupp : shellVarianceInf n ≤ target+5000*t^3 := by
    refine (csInf_le hBd ⟨uStar,huStar,rfl⟩).trans ?_
    have hh := (abs_le.mp hstar).2
    linarith only [hh]
  change |shellVarianceInf n-target| ≤ 5000*t^3
  rw [abs_le]
  constructor <;> linarith only [hlow,hupp]

/-- The actual shell infimum has an explicit second-order optimal expansion,
with a unique positive scalar parameter characterized by r coth r=3/2. -/
theorem shell_variance_inf_root_taylor {n : ℕ} (hn : 1440 ≤ n+1)
    {r : ℝ} (hr : 0 < r) (hroot : ShellHighDimScalar.zcoth r = 3/2) :
    let t : ℝ := 1/((n:ℝ)+1)
    |shellVarianceInf n - (t/2+t^2*(r^2-Real.log (2*Real.sinh r)-5/16))| ≤ 5000*t^3 := by
  dsimp only
  let uStar := ShellHighDimScalar.volumeParameter r
  obtain ⟨huStar,hball,hopt,hval⟩ := ShellHighDimScalar.volumeCoefficient_global_min hr hroot
  have he := actualHighDimCoefficient_eq_volume huStar
  have hopt' (v : ℝ) (hv : 0 ≤ v) :
      actualHighDimCoefficient uStar ≤ actualHighDimCoefficient v := by
    rcases hv.eq_or_lt with hh | hh
    · subst v
      rw [he,actualHighDimCoefficient_ball]
      exact hball.le
    · rw [he,actualHighDimCoefficient_eq_volume hh]
      exact (hopt v hh).1
  have hh := shell_variance_inf_taylor hn huStar.le hopt'
  dsimp only at hh
  simpa only [he,hval] using hh

#print axioms shell_variance_inf_taylor
#print axioms shell_variance_inf_root_taylor
end VarianceRadialError
