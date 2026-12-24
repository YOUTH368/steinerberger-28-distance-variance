/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessOuter
import OutwardConeWitnessRoot
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology Interval
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def calibratedConeWitness (c h:ℝ) : Set (ℝ×E) :=
  coneWitnessBody (1+h) (coneSlope c h) (coneJoinHeight c h)⁻¹

/-- All positive small-height witnesses are actual compact convex bodies,
with a matching inner cone, outer spherical top and spherical bottom. -/
theorem eventually_calibrated_witness {c:ℝ} (hc:0<c) (hc2:2<c^2) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,
      let K := calibratedConeWitness (E:=E) c h
      let R := coneRootRadius c h
      IsCompact K ∧ Convex ℝ K ∧ (1+h,(0:E))∈K ∧
      (∀ y:E, ‖y‖≤R → top K y=1+h-coneSlope c h*‖y‖) ∧
      (∀ y:E, R≤‖y‖ → ‖y‖<1 → top K y=Real.sqrt (1-‖y‖^2)) ∧
      (∀ y:E, ‖y‖<1 → (-Real.sqrt (1-‖y‖^2),y)∈K ∧
        ∀ z:ℝ, (z,y)∈K → -Real.sqrt (1-‖y‖^2)≤z) := by
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin
  filter_upwards [eventually_cone_parameters hc hc2,hp] with h H hh
  dsimp only at H ⊢
  rcases H with ⟨hR,hR1,hS,hunit,hq0,hqa,hjoin,hslope⟩
  let K := calibratedConeWitness (E:=E) c h
  obtain ⟨hcmp,hcv⟩ := compact_convex_coneWitnessBody (E:=E) (1+h) (coneSlope c h) _ hq0
  have hi (y:E) (hy:‖y‖≤coneRootRadius c h) :
      top K y=1+h-coneSlope c h*‖y‖ :=
    coneWitness_top_inner hq0 hR hR1.le hS hunit hjoin hslope y hy
  have hbot (y:E) (hy:‖y‖<1) := coneWitness_bottom hq0 hqa (inv_nonneg.mpr hS.le) y hy
  have hApex : (1+h,(0:E))∈K := by
    have ht := hi 0 (by simpa using hR.le)
    simp only [norm_zero,mul_zero,sub_zero] at ht
    have hb := (hbot 0 (by simp)).1
    rw [←ht]
    exact top_mem K hcmp 0 ⟨_,hb⟩
  refine ⟨hcmp,hcv,hApex,hi,?_,hbot⟩
  intro y hy hy1
  exact coneWitness_top_outer hq0 hR hS hunit hjoin hslope y hy hy1

/-- Verified local uniform error in the actual vertical defect for the
explicit admissible witness, on its varying cone disk. -/
theorem eventually_cone_slice_error {c T:ℝ} (hc:0<c) (hc2:2<c^2)
    (hT:c+Real.sqrt (c^2-2)<T) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ θ:E, ‖θ‖=1 →
      ∀ u∈Icc (0:ℝ) (coneRootScaled c h),
      let y := (Real.sqrt h*u) • θ
      let s := Real.sqrt (1-‖y‖^2)
      let a := top (calibratedConeWitness (E:=E) c h) y
      |(∫ z in min s a..max s a, |‖y‖^2+z^2-1|)/h^2 -
        (1-c*u+u^2/2)^2| ≤ 6*h*(1+c*T+T^2)^3 := by
  let M := 1+c*T+T^2
  have hTp : 0<T := by linarith [Real.sqrt_nonneg (c^2-2)]
  have hM : 0<M := by unfold M; positivity
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin
  have hsmall : ∀ᶠ h:ℝ in 𝓝[>] 0, h<1/(2*M) :=
    (eventually_lt_nhds (by positivity : 0<1/(2*M))).filter_mono nhdsWithin_le_nhds
  have hX : ∀ᶠ h:ℝ in 𝓝[>] 0, coneRootScaled c h<T :=
    ((cone_root_scaled_tendsto c).mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hT)
  filter_upwards [eventually_calibrated_witness (E:=E) hc hc2,hp,hsmall,hX] with h Hw hh hhs hX'
  dsimp only at Hw ⊢
  intro θ hθ u hu
  let y := (Real.sqrt h*u) • θ
  have hnorm : ‖y‖=Real.sqrt h*u := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg h) hu.1),hθ,mul_one]
  have hy : ‖y‖≤coneRootRadius c h := by
    rw [hnorm,coneRootRadius]
    exact mul_le_mul_of_nonneg_left hu.2 (Real.sqrt_nonneg h)
  have htop := Hw.2.2.2.1 y hy
  change top (calibratedConeWitness c h) y=1+h-coneSlope c h*‖y‖ at htop
  have ht : top (calibratedConeWitness c h) y=1+h*(1-c*u) := by
    rw [htop,hnorm,coneSlope,show c*Real.sqrt h*(Real.sqrt h*u)=c*(Real.sqrt h)^2*u by ring,
      Real.sq_sqrt hh.le]
    ring
  have hn2 : ‖y‖^2=h*u^2 := by rw [hnorm,mul_pow,Real.sq_sqrt hh.le]
  have hMu : u^2≤M := by
    have hs := pow_le_pow_left₀ hu.1 (hu.2.trans hX'.le) 2
    unfold M
    nlinarith [mul_nonneg hc.le hTp.le]
  have hMz : |1-c*u|≤M := by
    apply abs_le.mpr
    unfold M
    have hcu := mul_le_mul_of_nonneg_left (hu.2.trans hX'.le) hc.le
    constructor <;> nlinarith [mul_nonneg hc.le hu.1,mul_nonneg hc.le hTp.le,sq_nonneg T]
  have hsmall' : h*M≤1/2 := by
    have hm := (lt_div_iff₀ (by positivity : 0<2*M)).1 hhs
    nlinarith only [hm]
  change |(∫ z in min (Real.sqrt (1-‖y‖^2)) (top (calibratedConeWitness c h) y)..
      max (Real.sqrt (1-‖y‖^2)) (top (calibratedConeWitness c h) y), |‖y‖^2+z^2-1|)/h^2 -
      (1-c*u+u^2/2)^2|≤6*h*M^3
  rw [hn2,ht]
  exact OutwardVerticalDefect.physical_sphere_slice_error hh hsmall' hMu hMz

end OutwardTopGraph
#print axioms OutwardTopGraph.eventually_calibrated_witness
#print axioms OutwardTopGraph.eventually_cone_slice_error
