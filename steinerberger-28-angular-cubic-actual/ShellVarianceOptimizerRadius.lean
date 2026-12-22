/- SPDX-License-Identifier: MIT -/
import ShellVarianceOptimalValue

set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Filter Set
open scoped Topology
namespace VarianceRadialError

/-- The coefficient gap of a competitive near-minimizing actual shell. -/
theorem shell_competitive_coefficient_gap {n : ℕ} (hn : 1440 ≤ n+1)
    {u uStar err : ℝ} (hu : 0 ≤ u) (huStar : 0 ≤ uStar)
    (hopt : ∀ v ≥ 0, actualHighDimCoefficient uStar ≤ actualHighDimCoefficient v)
    (hcmp : actualShellVariance n u ≤ actualShellVariance n 0)
    (hNear : actualShellVariance n u ≤ actualShellVariance n uStar +
      (1/((n:ℝ)+1))^2*err) :
    let t : ℝ := 1/((n:ℝ)+1)
    0 ≤ actualHighDimCoefficient u-actualHighDimCoefficient uStar ∧
      actualHighDimCoefficient u-actualHighDimCoefficient uStar ≤ err+10000*t := by
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hcl : Real.log (uStar+1) ≤ 10 := by
    have hl := actualHighDimCoefficient_lower huStar
    have hs := hopt 0 (by norm_num)
    rw [actualHighDimCoefficient_ball] at hs
    linarith
  have hlog := shell_competitive_log_bound hn hu hcmp
  have hStar := (abs_le.mp (shell_unnormalized_variance_taylor_compact hn huStar hcl)).2
  have hU := (abs_le.mp (shell_unnormalized_variance_taylor_compact hn hu hlog)).1
  have hGap : t^2*(actualHighDimCoefficient u-actualHighDimCoefficient uStar) ≤ t^2*(err+10000*t) := by
    change actualShellVariance n u ≤ actualShellVariance n uStar+t^2*err at hNear
    change actualShellVariance n uStar-(t/2+t^2*actualHighDimCoefficient uStar) ≤ 5000*t^3 at hStar
    change -(5000*t^3) ≤ actualShellVariance n u-(t/2+t^2*actualHighDimCoefficient u) at hU
    linarith only [hStar,hU,hNear]
  exact ⟨sub_nonneg.mpr (hopt u hu),le_of_mul_le_mul_left hGap (sq_pos_of_pos ht)⟩

theorem shell_competitive_parameter_bound {n : ℕ} (hn : 1440 ≤ n+1)
    {u : ℝ} (hu : 0 ≤ u) (hcmp : actualShellVariance n u ≤ actualShellVariance n 0) :
    u ∈ Icc 0 (Real.exp 10-1) := by
  have hlog := shell_competitive_log_bound hn hu hcmp
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (show 0 < u+1 by linarith)] at he
  exact ⟨hu,by linarith⟩

/-- Compact uniqueness forces convergence of any competitive sequence whose
variance gap against the optimal scalar parameter is o(d⁻²). -/
theorem shell_near_minimizer_parameter_tendsto
    (u : ℕ → ℝ) (err : ℕ → ℝ) {uStar : ℝ} (huStar : 0 ≤ uStar)
    (hopt : ∀ v ≥ 0, actualHighDimCoefficient uStar ≤ actualHighDimCoefficient v ∧
      (actualHighDimCoefficient uStar = actualHighDimCoefficient v ↔ v=uStar))
    (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hcmp : ∀ᶠ n in atTop, actualShellVariance n (u n) ≤ actualShellVariance n 0)
    (hNear : ∀ᶠ n in atTop, actualShellVariance n (u n) ≤ actualShellVariance n uStar +
      (1/((n:ℝ)+1))^2*err n)
    (hErr : Tendsto err atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 uStar) := by
  let K := Icc (0:ℝ) (Real.exp 10-1)
  have hK : ∀ᶠ n in atTop, u n ∈ K := by
    filter_upwards [eventually_ge_atTop (1440:ℕ),hu,hcmp] with n hn hnu hnc
    exact shell_competitive_parameter_bound (by omega) hnu hnc
  have hGap : ∀ᶠ n in atTop, actualHighDimCoefficient (u n)-actualHighDimCoefficient uStar ≤
      err n+10000*(1/((n:ℝ)+1)) := by
    filter_upwards [eventually_ge_atTop (1440:ℕ),hu,hcmp,hNear] with n hn hnu hnc hnn
    exact (shell_competitive_coefficient_gap (by omega) hnu huStar
      (fun v hv => (hopt v hv).1) hnc hnn).2
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htErr : Tendsto (fun n : ℕ => err n+10000*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using hErr.add (ht.const_mul 10000)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := K ∩ {v : ℝ | ε ≤ dist v uStar}
  have hC : IsCompact C :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  by_cases hne : C.Nonempty
  · have hCont : ContinuousOn actualHighDimCoefficient C :=
      actualHighDimCoefficient_continuousOn.mono (fun x hx => hx.1.1)
    obtain ⟨v,hv,hMin⟩ := hC.exists_isMinOn hne hCont
    have hvne : v ≠ uStar := by
      intro h
      subst v
      have hd : ε ≤ dist uStar uStar := hv.2
      simp at hd
      linarith
    have hg : actualHighDimCoefficient uStar < actualHighDimCoefficient v :=
      lt_of_le_of_ne (hopt v hv.1.1).1 (fun h => hvne ((hopt v hv.1.1).2.mp h))
    have hsmall : ∀ᶠ n in atTop, err n+10000*(1/((n:ℝ)+1)) <
      actualHighDimCoefficient v-actualHighDimCoefficient uStar :=
      htErr.eventually (gt_mem_nhds (sub_pos.mpr hg))
    filter_upwards [hK,hGap,hsmall] with n hnK hng hns
    by_contra! hd
    have hnC : u n ∈ C := ⟨hnK,hd⟩
    have hm : actualHighDimCoefficient v ≤ actualHighDimCoefficient (u n) := hMin hnC
    linarith
  · filter_upwards [hK] with n hnK
    by_contra! hd
    exact hne ⟨u n,hnK,hd⟩

theorem actualHighDimCoefficient_root_optimum {r : ℝ} (hr : 0 < r)
    (hroot : ShellHighDimScalar.zcoth r = 3/2) :
    let uStar := ShellHighDimScalar.volumeParameter r
    0 < uStar ∧ ∀ v ≥ 0, actualHighDimCoefficient uStar ≤ actualHighDimCoefficient v ∧
      (actualHighDimCoefficient uStar = actualHighDimCoefficient v ↔ v=uStar) := by
  dsimp only
  obtain ⟨huStar,hball,hall,_⟩ := ShellHighDimScalar.volumeCoefficient_global_min hr hroot
  have he := actualHighDimCoefficient_eq_volume huStar
  refine ⟨huStar,?_⟩
  intro v hv
  rcases hv.eq_or_lt with h | h
  · subst v
    rw [he,actualHighDimCoefficient_ball]
    exact ⟨hball.le,by simp [hball.ne,huStar.ne]⟩
  · rw [he,actualHighDimCoefficient_eq_volume h]
    exact hall v h

/-- Every sequence of exact global shell minimizers converges to the unique
positive parameter characterized by r coth r=3/2. The hypothesis is needed
only eventually, not in the finitely many low dimensions. -/
theorem shell_minimizer_parameter_tendsto (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : ShellHighDimScalar.zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    Tendsto u atTop (𝓝 (ShellHighDimScalar.volumeParameter r)) := by
  obtain ⟨huStar,hopt⟩ := actualHighDimCoefficient_root_optimum hr hroot
  apply shell_near_minimizer_parameter_tendsto u (fun _ => 0) huStar.le hopt
  · exact hmin.mono fun _ h => h.1
  · exact hmin.mono fun _ h => h.2 0 (by norm_num)
  · filter_upwards [hmin] with n hn
    simpa using hn.2 (ShellHighDimScalar.volumeParameter r) huStar.le
  · exact tendsto_const_nhds

#print axioms shell_competitive_coefficient_gap
#print axioms shell_competitive_parameter_bound
#print axioms shell_near_minimizer_parameter_tendsto
#print axioms actualHighDimCoefficient_root_optimum
#print axioms shell_minimizer_parameter_tendsto


/-- The geometric inner/outer radius ratio associated with convergent positive
shell parameters has the leading correction d(1-a/R)→2r. -/
theorem shell_radius_ratio_gap_tendsto_of_parameter (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hU : Tendsto u atTop (𝓝 (ShellHighDimScalar.volumeParameter r))) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*(1-radius n (u n)/radius n (u n+1))) atTop (𝓝 (2*r)) := by
  let uStar := ShellHighDimScalar.volumeParameter r
  let L (v : ℝ) := relativeLog v v
  let t (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let f (n : ℕ) : ℝ := ((n:ℝ)+1)*(1-radius n (u n)/radius n (u n+1))
  have huStar : 0 < uStar := ShellHighDimScalar.volumeParameter_pos hr
  have hpos : ∀ᶠ n in atTop, 0 < u n := hU.eventually (lt_mem_nhds huStar)
  have hCont : ContinuousAt L uStar := by
    unfold L relativeLog
    fun_prop (disch := positivity)
  have hLstar : L uStar = 2*r := by
    have h := ShellHighDimScalar.parameter_volumeParameter hr
    change L uStar / 2 = r at h
    linarith
  have hL : Tendsto (fun n => L (u n)) atTop (𝓝 (2*r)) := by
    rw [← hLstar]
    exact hCont.tendsto.comp hU
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hBound : ∀ᶠ n in atTop, 0 ≤ L (u n)-f n ∧
      L (u n)-f n ≤ t n*(L (u n))^2/2 := by
    filter_upwards [hpos] with n hn
    let d : ℝ := (n:ℝ)+1
    let x := t n * L (u n)
    have hd : 0 < d := by dsimp [d]; positivity
    have hR : 0 < radius n (u n+1) := Real.rpow_pos_of_pos (by linarith) _
    have hL0 : 0 ≤ L (u n) := by
      unfold L relativeLog
      exact Real.log_nonneg ((one_le_div hn).mpr (by linarith))
    have hx : 0 ≤ x := by dsimp [x,t]; positivity
    have he : radius n (u n)/radius n (u n+1) = Real.exp (-x) := by
      rw [radius_eq_relativeExp hn.le hn]
      have hh : -relativeLog (u n) (u n) / ((n:ℝ)+1) = -x := by
        dsimp [x,t,L]
        ring
      rw [hh]
      field_simp [hR.ne']
    have hf : f n = d*(1-Real.exp (-x)) := by dsimp [f,d]; rw [he]
    have hA : 1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hB := (exp_neg_taylor_sq hx).1
    have hAx := mul_le_mul_of_nonneg_left hA hd.le
    have hBx := mul_le_mul_of_nonneg_left (sub_nonneg.mp (show 0 ≤ 1-x+x^2/2-Real.exp (-x) from hB)) hd.le
    have hdT : d*t n = 1 := by dsimp [d,t]; field_simp
    have hdX : d*x = L (u n) := by dsimp [x]; rw [← mul_assoc,hdT,one_mul]
    have hdX2 : d*x^2 = t n*(L (u n))^2 := by
      have h : d*x^2 = (d*t n)*t n*(L (u n))^2 := by dsimp [x]; ring
      rw [h,hdT,one_mul]
    rw [hf]
    constructor <;> linarith only [hAx,hBx,hdX,hdX2]
  have hTop : Tendsto (fun n => t n*(L (u n))^2/2) atTop (𝓝 0) := by
    simpa using (ht.mul (hL.pow 2)).div_const 2
  have hRem : Tendsto (fun n => L (u n)-f n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop
      (hBound.mono fun _ h => h.1) (hBound.mono fun _ h => h.2)
  have hf := hL.sub hRem
  convert hf using 1
  · funext n
    dsimp [f]
    ring
  · ring_nf

/-- Actual minimizing shells exhibit the leading radius-ratio correction. -/
theorem shell_minimizer_radius_ratio_gap_tendsto (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : ShellHighDimScalar.zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*(1-radius n (u n)/radius n (u n+1))) atTop (𝓝 (2*r)) :=
  shell_radius_ratio_gap_tendsto_of_parameter u hr (shell_minimizer_parameter_tendsto u hr hroot hmin)

#print axioms shell_radius_ratio_gap_tendsto_of_parameter
#print axioms shell_minimizer_radius_ratio_gap_tendsto

end VarianceRadialError
