/- SPDX-License-Identifier: MIT -/
import SharpAsymptoticAnnulusRigidity
import SharpLipschitzAnnulusLower
import OutwardSphereProfileLipschitz
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def axisSphereDeviation (K:Set E) (e:E) (he:‖e‖=1) (h:ℝ) (x:(ℝ∙e)ᗮ) : ℝ :=
  normalizedSphereDeviation (axisProductBody K e he) h x

/-- The complete limiting actual upper profile, cone inside the calibrated
disk and the spherical paraboloid outside it. -/
def calibratedFullTopProfile (e:E) (x:(ℝ∙e)ᗮ) : ℝ :=
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  if ‖x‖≤T then calibratedTopProfile (Module.finrank ℝ (ℝ∙e)ᗮ) T x else -‖x‖^2/2

end OutwardTopGraph

namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Outside the calibrated cone disk, the actual normalized upper profile
converges uniformly to the spherical paraboloid on every fixed bounded
annulus, including both annular boundaries. -/
theorem asymptotic_optimal_annulus_uniform
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R:ℝ) (hTR:calibratedRadius (Module.finrank ℝ E:ℝ)≤R) :
    ∀ ε:ℝ,0<ε → ∀ᶠ i in l,
      ∀ x:(ℝ∙e i)ᗮ,
        calibratedRadius (Module.finrank ℝ E:ℝ)≤‖x‖ → ‖x‖≤R →
        |axisSphereDeviation (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x|<ε := by
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let m := Module.finrank ℝ E-1
  let A := sphereProfileLipschitzBound (R+1)
  let W := outwardVolumeRatio e₀
  let H := fun i=>unitHausdorff (K i)
  let Q := fun i=>axisTopAnnulusEnergy (closure (K i)) (e i) (he i) (H i) T (R+1)
  have hQ := asymptotic_optimal_annulus_L2 e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
    (R+1) (by linarith only [hTR])
  change Tendsto Q l (𝓝 0) at hQ
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hm : 0<m := by dsimp [m]; omega
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hR : 0<R := hT.trans_le hTR
  have hA : 0<A := by unfold A sphereProfileLipschitzBound; positivity
  have hW : 0<W := by
    unfold W outwardVolumeRatio
    have h₁ : 0<(volume:Measure (ℝ∙e₀)ᗮ).real (closedBall 0 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
    have h₂ : 0<(volume:Measure E).real (closedBall (0:E) 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
    exact div_pos h₁ h₂
  intro ε hε
  let ρ := min (1/4:ℝ) (ε/(6*(A+1)))
  have hρ : 0<ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : 3*ρ≤1 := by have h := min_le_left (1/4:ℝ) (ε/(6*(A+1))); change ρ≤1/4 at h; linarith
  have hsmall : 3*ρ*A≤ε/2 := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<6*(A+1))).1 (min_le_right (1/4:ℝ) (ε/(6*(A+1))))
    change ρ*(6*(A+1))≤ε at hh
    nlinarith only [hh,hρ.le]
  let c := (ε/2)^2*ρ^m*W
  have hc : 0<c := by unfold c; positivity
  have hQsmall := hQ.eventually (Iio_mem_nhds hc)
  let δ := 1/(16*(1+(R+3)^2))
  have hδ : 0<δ := by unfold δ; positivity
  have hHsmall := hH.eventually (Iio_mem_nhds hδ)
  filter_upwards [hQsmall,hHsmall,hPos,hAdm,hApex] with i hQi hHi hpi hAi hap
  intro x hxT hxR
  by_contra! hn
  let h := H i
  have hh : 0<h := hpi
  have hhδ : h<δ := hHi
  have hProd : h*(16*(1+(R+3)^2))<1 := (lt_div_iff₀ (by positivity : (0:ℝ)<16*(1+(R+3)^2))).1 hhδ
  have hh1 : h≤1/4 := by nlinarith [mul_nonneg hh.le (sq_nonneg (R+3))]
  have hsafe : h*(R+3)^2<(1-h)^2 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4)
      (show (3:ℝ)/4≤1-h by linarith) 2
    nlinarith only [hProd,hh,hpow]
  have hsafeR : h*(R+1)^2<(1-h)^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤R+1) (by linarith : R+1≤R+3) 2) hh.le).trans_lt hsafe
  rcases hAi with ⟨hcv,hV,hcenter⟩
  let L := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVL : (volume:Measure E) B=(volume:Measure E) L := hV.trans hVol.symm
  have hL0 : (volume:Measure E) L≠0 := hVL.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hLt : (volume:Measure E) L≠∞ := hVL.symm.trans_ne measure_closedBall_lt_top.ne
  have hbL := convex_isBounded_of_positive_finite_volume L isClosed_closure.measurableSet hcv.closure hL0 hLt
  have hcL : IsCompact L := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbL⟩
  have hneL : L.Nonempty := by
    by_contra hnn
    exact hL0 (by rw [Set.not_nonempty_iff_eq_empty.mp hnn,measure_empty])
  have hHL : hausdorffDist L B=h := rfl
  have hGeo := compact_convex_hausdorff_annulus_dichotomy L hcL hcv.closure hneL (hHL ▸ hh)
  dsimp only at hGeo
  rw [hHL] at hGeo
  let P := (ℝ∙e i)ᗮ
  let Kp := axisProductBody L (e i) (he i)
  have he0 : e i≠0 := by
    intro h'
    have hh' := he i
    simp [h'] at hh'
  have hLdim : Module.finrank ℝ (ℝ∙e i)=1 := finrank_span_singleton he0
  have hdim : Module.finrank ℝ P=m := by
    have hh := (ℝ∙e i).finrank_add_finrank_orthogonal
    dsimp [P,m]
    omega
  have hmP : 0<Module.finrank ℝ P := by rw [hdim]; exact hm
  obtain ⟨hF,hFe,hN⟩ := canonicalAxisCoordinates_data (e i) (he i)
  obtain ⟨hcP,hcvP,hiP,hoP,hapP,_⟩ := ambient_apex_transport_of_coordinates L hcL hcv.closure
    (e i) (canonicalAxisCoordinates (e i) (he i)) hF hFe hN hh (by linarith) hGeo.1 hGeo.2.1 hap
  have hsafe' : h*(R+1+2)^2<(1-h)^2 := by ring_nf at hsafe ⊢; exact hsafe
  have hLip := normalizedSphereDeviation_lipschitz Kp hcP hcvP hmP hh
    (by linarith) (show 0<R+1 by positivity) hsafe' hiP hoP hapP
  have hInt : IntegrableOn (fun x:P=>axisSphereDeviation L (e i) (he i) h x^2)
      (closedBall 0 (R+1)\closedBall 0 T) volume := by
    change IntegrableOn (normalizedTopEnergy Kp h) (closedBall 0 (R+1)\closedBall 0 T) volume
    apply IntegrableOn.mono_set _ sdiff_subset
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (normalizedTopEnergy_continuousOn Kp hcP hcvP hh (by linarith) hsafeR hiP)
  have hLow := lipschitz_annulus_L2_lower_of_large (axisSphereDeviation L (e i) (he i) h)
    hT hA.le hρ hρ1 hε hsmall hLip hInt x hxT hxR hn
  let V := (volume:Measure E).real (closedBall (0:E) 1)
  have hVpos : 0<V := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hLow' := div_le_div_of_nonneg_right hLow hVpos.le
  have hEq : ((ε/2)^2*ρ^(Module.finrank ℝ P)*(volume:Measure P).real (closedBall 0 1))/V=c := by
    rw [hdim]
    unfold c W outwardVolumeRatio V
    rw [transverse_volume_independent (e i) e₀ (he i) he₀]
    ring
  change ((ε/2)^2*ρ^(Module.finrank ℝ P)*(volume:Measure P).real (closedBall 0 1))/V≤Q i at hLow'
  rw [hEq] at hLow'
  exact (not_le_of_gt hQi) hLow'

/-- Full locally uniform normalized cap profile: on EVERY fixed bounded
transverse disk, the actual asymptotically optimal upper graph approaches
one explicit piecewise radial profile, the calibrated cone inside its
matching radius and the spherical paraboloid outside. -/
theorem asymptotic_optimal_full_profile_locally_uniform
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R:ℝ) (hTR:calibratedRadius (Module.finrank ℝ E:ℝ)≤R) :
    ∀ ε:ℝ,0<ε → ∀ᶠ i in l, ∀ x:(ℝ∙e i)ᗮ, ‖x‖≤R →
      |normalizedTopHeight (axisProductBody (closure (K i)) (e i) (he i))
        (unitHausdorff (K i)) x-calibratedFullTopProfile (e i) x|<ε := by
  intro ε hε
  filter_upwards [
    asymptotic_optimal_outward_axis_uniform e₀ he₀ hd K hAdm hPos hH hRatio e he hApex ε hε,
    asymptotic_optimal_annulus_uniform e₀ he₀ hd K hAdm hPos hH hRatio e he hApex R hTR ε hε
  ] with i hi ho
  intro x hx
  by_cases hT:‖x‖≤calibratedRadius (Module.finrank ℝ E:ℝ)
  · unfold calibratedFullTopProfile
    rw [if_pos hT]
    exact hi x (by simpa only [mem_closedBall,dist_zero_right] using hT)
  · unfold calibratedFullTopProfile
    rw [if_neg hT]
    have hh := ho x (le_of_not_ge hT) hx
    unfold axisSphereDeviation normalizedSphereDeviation at hh
    rw [neg_div,sub_neg_eq_add]
    exact hh

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_annulus_uniform
#print axioms SharpMomentGeometry.asymptotic_optimal_full_profile_locally_uniform
