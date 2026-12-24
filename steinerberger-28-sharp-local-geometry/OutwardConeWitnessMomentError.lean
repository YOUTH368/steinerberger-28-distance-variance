/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessMomentFubini
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal Interval
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def coneRadialPolynomial (c u:ℝ) : ℝ := (1-c*u+u^2/2)^2

/-- True normalized witness raw moment differs from the actual Haar integral
of the calibrated radial polynomial by an explicit O(h) bound. -/
theorem eventually_witness_normalized_moment_error {c T:ℝ} (hc:0<c) (hc2:2<c^2)
    (hT:c+Real.sqrt (c^2-2)<T) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,
      |witnessRawMoment (E:=E) c h / h^(((Module.finrank ℝ E:ℝ)+4)/2) -
        (∫ y:E in closedBall 0 (coneRootScaled c h), coneRadialPolynomial c ‖y‖)| ≤
      6*h*(1+c*T+T^2)^3 * (coneRootScaled c h)^(Module.finrank ℝ E) *
        (volume : Measure E).real (closedBall (0:E) 1) := by
  let m := Module.finrank ℝ E
  let M := 1+c*T+T^2
  have hTp : 0<T := by linarith [Real.sqrt_nonneg (c^2-2)]
  have hM : 0<M := by unfold M; positivity
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin
  have hsmall : ∀ᶠ h:ℝ in 𝓝[>] 0, h<1/(2*M) :=
    (eventually_lt_nhds (by positivity : 0<1/(2*M))).filter_mono nhdsWithin_le_nhds
  have hX : ∀ᶠ h:ℝ in 𝓝[>] 0, coneRootScaled c h<T :=
    ((cone_root_scaled_tendsto c).mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hT)
  filter_upwards [eventually_witness_moment_fubini (E:=E) hc hc2 hT,
    eventually_cone_parameters hc hc2,hp,hsmall,hX] with h hF hP hh hhs hX'
  dsimp only at hP
  rcases hP with ⟨hR,hR1,hS,hunit,hq0,hqa,hjoin,hslope⟩
  let X := coneRootScaled c h
  let R := coneRootRadius c h
  let D := closedBall (0:E) R
  let B := closedBall (0:E) X
  let f : E→ℝ := fun y=>witnessSliceMoment c h y/h^2
  let p : E→ℝ := fun y=>coneRadialPolynomial c (‖y‖/Real.sqrt h)
  let W := (Real.sqrt h)^m
  let err := 6*h*M^3
  have hs : 0<Real.sqrt h := Real.sqrt_pos.mpr hh
  have hX0 : 0<X := by
    change 0<coneRootScaled c h
    exact pos_of_mul_pos_right hR hs.le
  have hW : 0<W := pow_pos hs _
  have hD : MeasurableSet D := isClosed_closedBall.measurableSet
  have hfInt : IntegrableOn f D volume := hF.1.div_const _
  have hpInt : IntegrableOn p D volume := ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    (by unfold p coneRadialPolynomial; fun_prop)
  have herr0 : 0≤err := by unfold err; positivity
  have hpoint (y:E) (hy:y∈D) : |f y-p y|≤err := by
    let u := ‖y‖/Real.sqrt h
    have hu0 : 0≤u := div_nonneg (norm_nonneg _) hs.le
    have hu1 : u≤X := by
      apply (div_le_iff₀ hs).2
      have hyR : ‖y‖≤R := by simpa only [D,mem_closedBall,dist_zero_right] using hy
      simpa [R,coneRootRadius,mul_comm] using hyR
    have hrepr : ‖y‖=Real.sqrt h*u := by unfold u; field_simp
    have hn2 : ‖y‖^2=h*u^2 := by rw [hrepr,mul_pow,Real.sq_sqrt hh.le]
    have ha : 1+h-coneSlope c h*‖y‖=1+h*(1-c*u) := by
      rw [hrepr,coneSlope,show c*Real.sqrt h*(Real.sqrt h*u)=c*(Real.sqrt h)^2*u by ring,
        Real.sq_sqrt hh.le]
      ring
    have huM : u^2≤M := by
      have hp := pow_le_pow_left₀ hu0 (hu1.trans hX'.le) 2
      unfold M
      nlinarith [mul_nonneg hc.le hTp.le]
    have hzM : |1-c*u|≤M := by
      apply abs_le.mpr
      unfold M
      have hm := mul_le_mul_of_nonneg_left (hu1.trans hX'.le) hc.le
      constructor <;> nlinarith [mul_nonneg hc.le hu0,mul_nonneg hc.le hTp.le,sq_nonneg T]
    have hsmall' : h*M≤1/2 := by
      have hm := (lt_div_iff₀ (by positivity : 0<2*M)).1 hhs
      nlinarith only [hm]
    unfold f witnessSliceMoment p coneRadialPolynomial err
    change |(∫ z in min (Real.sqrt (1-‖y‖^2)) (1+h-coneSlope c h*‖y‖)..
      max (Real.sqrt (1-‖y‖^2)) (1+h-coneSlope c h*‖y‖), |‖y‖^2+z^2-1|)/h^2 -
      (1-c*u+u^2/2)^2|≤6*h*M^3
    rw [hn2,ha]
    exact OutwardVerticalDefect.physical_sphere_slice_error hh hsmall' huM hzM
  have hbound : |(∫ y:E in D,f y)-(∫ y:E in D,p y)|≤
      err*(volume : Measure E).real D := by
    rw [←integral_sub hfInt hpInt,←Real.norm_eq_abs]
    let μ := (volume : Measure E).restrict D
    have hfin : μ univ≠∞ := by unfold μ; rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top.ne
    let _ : IsFiniteMeasure μ := (isFiniteMeasure_iff μ).2 hfin.lt_top
    have hb : ∀ᵐ y ∂μ, ‖f y-p y‖≤err := by
      filter_upwards [ae_restrict_mem hD] with y hy
      simpa only [Real.norm_eq_abs] using hpoint y hy
    have hi := norm_integral_le_of_norm_le_const (C:=err) hb
    change ‖∫ y:E,f y-p y ∂μ‖≤_
    have hμ : μ.real univ=(volume : Measure E).real D := by unfold μ Measure.real; rw [Measure.restrict_apply_univ]
    rw [hμ] at hi
    exact hi
  have hscale : (∫ y:E in D,p y)=W*∫ x:E in B,coneRadialPolynomial c ‖x‖ := by
    have hscl := setIntegral_closedBall_dilation (volume : Measure E) p hs hpInt
    have heq (x:E) : p (Real.sqrt h•x)=coneRadialPolynomial c ‖x‖ := by
      unfold p
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_comm, mul_div_cancel_right₀ _ hs.ne']
    simp_rw [heq] at hscl
    exact hscl
  have hfscale : (∫ y:E in D,f y)=witnessRawMoment (E:=E) c h/h^2 := by
    unfold f
    rw [integral_div,hF.2]
  have hvol : (volume : Measure E).real D=W*X^m*(volume : Measure E).real (closedBall (0:E) 1) := by
    rw [Measure.addHaar_real_closedBall' volume (0:E) hR.le]
    change (Real.sqrt h*X)^m*_ = _
    rw [mul_pow]
  have hpow : h^2*W=h^(((m:ℝ)+4)/2) := by
    unfold W
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast (h^(1/2:ℝ)) m,←Real.rpow_mul hh.le]
    rw [←Real.rpow_natCast h 2,←Real.rpow_add hh]
    congr 1
    ring
  rw [hfscale,hscale,hvol] at hbound
  change |witnessRawMoment (E:=E) c h/h^(((m:ℝ)+4)/2) -
    (∫ x:E in B,coneRadialPolynomial c ‖x‖)| ≤ err*X^m*(volume : Measure E).real (closedBall (0:E) 1)
  rw [←hpow]
  apply le_of_mul_le_mul_left _ hW
  calc
    W*|witnessRawMoment (E:=E) c h/(h^2*W) - (∫ x:E in B,coneRadialPolynomial c ‖x‖)| =
      |W*(witnessRawMoment (E:=E) c h/(h^2*W) - (∫ x:E in B,coneRadialPolynomial c ‖x‖))| := by rw [abs_mul,abs_of_pos hW]
    _ ≤ _ := by
      have heq : W*(witnessRawMoment (E:=E) c h/(h^2*W) - (∫ x:E in B,coneRadialPolynomial c ‖x‖)) =
        witnessRawMoment (E:=E) c h/h^2-W*(∫ x:E in B,coneRadialPolynomial c ‖x‖) := by field_simp
      rw [heq]
      exact hbound.trans_eq (by ring)

end OutwardTopGraph
#print axioms OutwardTopGraph.eventually_witness_normalized_moment_error
