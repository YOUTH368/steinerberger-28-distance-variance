/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessPolynomial
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal Interval
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def calibratedConeRadius (m:ℕ) : ℝ := Real.sqrt (2*((m:ℝ)+3)/((m:ℝ)+1))
def calibratedConeSlope (m:ℕ) : ℝ :=
    let U := calibratedConeRadius m
    (1+U^2/2)/U

def calibratedConeMomentCoefficient (E:Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  let m := Module.finrank ℝ E
  (volume:Measure E).real (closedBall (0:E) 1)*
    (8*(calibratedConeRadius m)^m/(((m:ℝ)+1)^2*((m:ℝ)+2)*((m:ℝ)+4)))

/-- The actual raw full weighted symmetric-difference moment of the
explicit compact convex witness has precisely the sharp calibrated
leading coefficient in every transverse dimension m≥1. -/
theorem calibrated_witness_raw_moment_limit (hm:0<Module.finrank ℝ E) :
    let m := Module.finrank ℝ E
    let c := calibratedConeSlope m
    Tendsto (fun h:ℝ=> witnessRawMoment (E:=E) c h / h^(((m:ℝ)+4)/2))
      (𝓝[>] 0) (𝓝 (calibratedConeMomentCoefficient E)) := by
  dsimp only
  let m := Module.finrank ℝ E
  let k := m-1
  let U := calibratedConeRadius m
  let c := calibratedConeSlope m
  let ω := (volume:Measure E).real (closedBall (0:E) 1)
  let L := calibratedConeMomentCoefficient E
  have hU : 0<U := by unfold U calibratedConeRadius; positivity
  have hU2 : U^2=2*((m:ℝ)+3)/((m:ℝ)+1) := by
    unfold U calibratedConeRadius
    rw [Real.sq_sqrt (by positivity)]
  have hUgt : 2<U^2 := by
    rw [hU2]
    apply (lt_div_iff₀ (by positivity : (0:ℝ)<(m:ℝ)+1)).2
    linarith
  have hc0 : 0<c := by unfold c calibratedConeSlope; positivity
  have hcU : U*c=1+U^2/2 := by unfold c calibratedConeSlope; change U*((1+U^2/2)/U)=_; field_simp
  have hδ : 0<U-c := by
    by_contra! hn
    have H := mul_nonpos_of_nonneg_of_nonpos hU.le hn
    rw [mul_sub,hcU,←pow_two] at H
    linarith
  have hcsq : (U-c)^2=c^2-2 := by nlinarith only [hcU]
  have hc2 : 2<c^2 := by nlinarith [sq_pos_of_pos hδ]
  have hroot : c+Real.sqrt (c^2-2)=U := by rw [←hcsq,Real.sqrt_sq hδ.le]; ring
  have hX : Tendsto (coneRootScaled c) (𝓝[>] 0) (𝓝 U) := by
    have h := calibrated_root_limit hU hUgt
    exact h.mono_left nhdsWithin_le_nhds
  have hk : k+1=m := Nat.sub_add_cancel hm
  have hk' : (k:ℝ)+1=(m:ℝ) := by exact_mod_cast hk
  have hcal : U^2/2=ConeCalibration.b ((k:ℝ)+1) := by
    rw [hU2,hk']
    unfold ConeCalibration.b
    ring
  have hval := calibrated_radial_polynomial_integral k U hU hcal
  change (∫ t:ℝ in (0:ℝ)..U,coneRadialPolynomial c t*t^k)=_ at hval
  have hpoly : Tendsto (fun h:ℝ=>∫ t:ℝ in (0:ℝ)..coneRootScaled c h,
      coneRadialPolynomial c t*t^k) (𝓝[>] 0)
      (𝓝 (∫ t:ℝ in (0:ℝ)..U,coneRadialPolynomial c t*t^k)) :=
    ((cone_radial_polynomial_integral_continuous c k).continuousAt.tendsto).comp hX
  have hout : (m:ℝ)*ω*(∫ t:ℝ in (0:ℝ)..U,coneRadialPolynomial c t*t^k)=L := by
    rw [hval,hk]
    unfold L calibratedConeMomentCoefficient
    change (m:ℝ)*ω*(8/(((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5))*U^m)=
      ω*(8*U^m/(((m:ℝ)+1)^2*((m:ℝ)+2)*((m:ℝ)+4)))
    have h2 : (k:ℝ)+2=(m:ℝ)+1 := by linarith
    have h3 : (k:ℝ)+3=(m:ℝ)+2 := by linarith
    have h5 : (k:ℝ)+5=(m:ℝ)+4 := by linarith
    rw [hk',h2,h3,h5]
    have hm0 : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    field_simp
  have hJ : Tendsto (fun h:ℝ=>∫ y:E in closedBall 0 (coneRootScaled c h),
      coneRadialPolynomial c ‖y‖) (𝓝[>] 0) (𝓝 L) := by
    have H := hpoly.const_mul ((m:ℝ)*ω)
    rw [hout] at H
    apply H.congr'
    have hpos : ∀ᶠ h:ℝ in 𝓝[>] 0, 0≤coneRootScaled c h := by
      filter_upwards [hX.eventually (Ioi_mem_nhds hU)] with h hh
      exact hh.le
    filter_upwards [hpos] with h hh
    exact (cone_radial_polynomial_haar (E:=E) c _ hh hm).symm
  let T := U+1
  have hT : c+Real.sqrt (c^2-2)<T := by rw [hroot]; unfold T; linarith
  let M := 1+c*T+T^2
  let err := fun h:ℝ => 6*h*M^3*(coneRootScaled c h)^m*ω
  have he0 : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have H := ((((hh.const_mul 6).mul_const (M^3)).mul (hX.pow m)).mul_const ω)
    simpa [err] using H
  let F := fun h:ℝ=>witnessRawMoment (E:=E) c h/h^(((m:ℝ)+4)/2)
  let J := fun h:ℝ=>∫ y:E in closedBall 0 (coneRootScaled c h),coneRadialPolynomial c ‖y‖
  have hlow : ∀ᶠ h in 𝓝[>] (0:ℝ), J h-err h≤F h := by
    filter_upwards [eventually_witness_normalized_moment_error (E:=E) hc0 hc2 hT] with h H
    change |F h-J h|≤err h at H
    linarith [(abs_le.mp H).1]
  have hhigh : ∀ᶠ h in 𝓝[>] (0:ℝ), F h≤J h+err h := by
    filter_upwards [eventually_witness_normalized_moment_error (E:=E) hc0 hc2 hT] with h H
    change |F h-J h|≤err h at H
    linarith [(abs_le.mp H).2]
  have hlo : Tendsto (fun h=>J h-err h) (𝓝[>] 0) (𝓝 L) := by simpa using hJ.sub he0
  have hhi : Tendsto (fun h=>J h+err h) (𝓝[>] 0) (𝓝 L) := by simpa using hJ.add he0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi hlow hhigh

end OutwardTopGraph
#print axioms OutwardTopGraph.calibrated_witness_raw_moment_limit
