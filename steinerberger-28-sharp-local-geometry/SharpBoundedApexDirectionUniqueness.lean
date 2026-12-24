/- SPDX-License-Identifier: MIT -/
import SharpAsymptoticMomentSaturation
import OutwardSecondApexActualGap
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Quantitative bounded-separation branch of asymptotic axis uniqueness:
for every ε>0, eventually ALL attaining pairs differ by less than ε√h.
Given an eventual uniform eight-square-root-height bound, the full
locally uniform blow-up excludes all nonvanishing intermediate separation.
No uniqueness of an exact finite-height apex or the whole body is claimed. -/
theorem asymptotic_optimal_bounded_apex_axes_uniformly_unique
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (hSep:∀ᶠ i in l, ∀ e f:E, ‖e‖=1 → ‖f‖=1 →
      (1+unitHausdorff (K i))•e∈closure (K i) →
      (1+unitHausdorff (K i))•f∈closure (K i) →
      ‖e-f‖≤8*Real.sqrt (unitHausdorff (K i))) :
    ∀ ε:ℝ,0<ε → ∀ᶠ i in l, ∀ e f:E, ‖e‖=1 → ‖f‖=1 →
      (1+unitHausdorff (K i))•e∈closure (K i) →
      (1+unitHausdorff (K i))•f∈closure (K i) →
      ‖e-f‖<ε*Real.sqrt (unitHausdorff (K i)) := by
  classical
  intro ε hε
  let H := fun i=>unitHausdorff (K i)
  let η := min (ε/4) 1
  have hη : 0<η := lt_min (by positivity) zero_lt_one
  have hExist := asymptotic_optimal_eventual_outward e₀ he₀ hd K hAdm hPos hH hRatio
  -- Choose a potentially violating pair where it exists, but still choose
  -- a genuine outward axis whenever possible outside the violating region.
  let Bad := fun i:ι=>∃ e f:E, ‖e‖=1 ∧ ‖f‖=1 ∧
    (1+H i)•e∈closure (K i) ∧ (1+H i)•f∈closure (K i) ∧
    ε*Real.sqrt (H i)≤‖e-f‖
  let Good := fun i:ι=>∃ e:E,‖e‖=1 ∧ (1+H i)•e∈closure (K i)
  let e := fun i:ι=>if hb:Bad i then Classical.choose hb
    else if hg:Good i then Classical.choose hg else e₀
  let f := fun i:ι=>if hb:Bad i then Classical.choose (Classical.choose_spec hb) else e₀
  have he : ∀ i,‖e i‖=1 := by
    intro i
    unfold e
    split
    · rename_i hb
      exact (Classical.choose_spec (Classical.choose_spec hb)).1
    · split
      · rename_i hg
        exact (Classical.choose_spec hg).1
      · exact he₀
  have hf : ∀ i,‖f i‖=1 := by
    intro i
    unfold f
    split
    · rename_i hb
      exact (Classical.choose_spec (Classical.choose_spec hb)).2.1
    · exact he₀
  have hApexE : ∀ᶠ i in l,(1+H i)•e i∈closure (K i) := by
    filter_upwards [hExist] with i hg
    have hg' : Good i := hg
    unfold e
    split
    · rename_i hb
      exact (Classical.choose_spec (Classical.choose_spec hb)).2.2.1
    · exact (Classical.choose_spec hg').2
  have hR : calibratedRadius (Module.finrank ℝ E:ℝ)≤16 := by
    let d : ℝ := Module.finrank ℝ E
    have hd' : 2≤d := by dsimp [d]; exact_mod_cast hd
    have hd0 : 0<d := by linarith
    have hT2 : (calibratedRadius d)^2=2*(d+2)/d := Real.sq_sqrt (by positivity)
    have hTle : (calibratedRadius d)^2≤4 := by rw [hT2]; apply (div_le_iff₀ hd0).2; linarith
    have hT0 : 0≤calibratedRadius d := Real.sqrt_nonneg _
    change calibratedRadius d≤16
    nlinarith
  have hProf := asymptotic_optimal_full_profile_locally_uniform e₀ he₀ hd K hAdm hPos hH hRatio e he hApexE
    16 hR (η/2) (by positivity)
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  have hSmallη := hH.eventually (Iio_mem_nhds (show (0:ℝ)<η/8192 by positivity))
  filter_upwards [hSep,hProf,hSmall,hSmallη,hPos,hAdm] with i hsep hprof hsmall hsη hp ha
  have hNoBad : ¬Bad i := by
    intro hb
    have hE : e i=Classical.choose hb := by unfold e; rw [dif_pos hb]
    have hF : f i=Classical.choose (Classical.choose_spec hb) := by unfold f; rw [dif_pos hb]
    have hSpec := Classical.choose_spec (Classical.choose_spec hb)
    have hδlo : ε*Real.sqrt (H i)≤‖e i-f i‖ := by rw [hE,hF]; exact hSpec.2.2.2.2
    have hApe : (1+H i)•e i∈closure (K i) := by rw [hE]; exact hSpec.2.2.1
    have hApf : (1+H i)•f i∈closure (K i) := by rw [hF]; exact hSpec.2.2.2.1
    have hδhi := hsep (e i) (f i) (he i) (hf i) hApe hApf
    rcases ha with ⟨hcv,hV,hcenter⟩
    let L := closure (K i)
    let B := closedBall (0:E) 1
    obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
    have hVL : (volume:Measure E) B=(volume:Measure E) L := hV.trans hVol.symm
    have hL0 : (volume:Measure E) L≠0 := hVL.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    have hLt : (volume:Measure E) L≠∞ := hVL.symm.trans_ne measure_closedBall_lt_top.ne
    have hbL := convex_isBounded_of_positive_finite_volume L isClosed_closure.measurableSet hcv.closure hL0 hLt
    have hcL : IsCompact L := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbL⟩
    obtain ⟨y,hy,hgap⟩ := second_apex_actual_profile_gap L hcL hd (e i) (f i) (he i) (hf i)
      hp hsmall.le hε hδhi hδlo hApf
    have hpr := hprof y hy
    have hpr' := (abs_lt.mp hpr).2
    change H i<η/8192 at hsη
    change η-2048*H i≤_ at hgap
    linarith only [hgap,hpr',hsη,hη]
  intro x y hx hy hapx hapy
  by_contra! hn
  exact hNoBad ⟨x,y,hx,hy,hapx,hapy,hn⟩


end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_bounded_apex_axes_uniformly_unique
