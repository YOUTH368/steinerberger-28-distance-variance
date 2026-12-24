/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessVolume
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The exact cone with calibrated slope has the correct Hausdorff
annulus, not merely a larger multiple of the chosen height. -/
theorem eventually_cone_witness_annulus {c:ℝ} (hc:0<c) (hc2:2<c^2) (hc4:c^2≤4) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,
    let K := calibratedConeWitness (E:=E) c h
    ballSquared (1-h)⊆K ∧ K⊆ballSquared (1+h) := by
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
  have hs : ∀ᶠ h:ℝ in 𝓝[>] 0,h<1 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hs,eventually_cone_parameters hc hc2,
    eventually_calibrated_witness (E:=E) hc hc2] with h hh hh1 H HW
  dsimp only at H HW ⊢
  rcases H with ⟨hR,hR1,hS,hunit,hq0,hqa,hjoin,hslope⟩
  let K := calibratedConeWitness (E:=E) c h
  let R := coneRootRadius c h
  let S := coneJoinHeight c h
  let q := coneSlope c h
  have hq2 : q^2=c^2*h := by unfold q coneSlope; rw [mul_pow,Real.sq_sqrt hh.le]
  constructor
  · rintro ⟨z,y⟩ hy
    change z^2+‖y‖^2≤(1-h)^2 at hy
    refine ⟨ball_subset_rounded _ ?_,?_⟩
    · change z^2+‖y‖^2≤(1:ℝ)^2
      nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1.le)]
    · change z+q*‖y‖≤1+h
      have hC : (z+q*‖y‖)^2≤(1+q^2)*(z^2+‖y‖^2) := by
        nlinarith [sq_nonneg (q*z-‖y‖)]
      have hT : (1+q^2)*((1-h)^2)≤(1+h)^2 := by
        rw [hq2]
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc4 hh.le)
          (sq_nonneg (1-h))
        nlinarith only [hm, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) (show 4*h-8≤0 by linarith)]
      have hSq := hC.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans hT)
      nlinarith [sq_nonneg (z+q*‖y‖-(1+h))]
  · rintro ⟨z,y⟩ hx
    have hyn : ‖y‖≤1 := rounded_horizontal_norm_le hx.1
    by_cases hy : ‖y‖<1
    · have hzlower := (HW.2.2.2.2.2 y hy).2 z hx
      let b := Real.sqrt (1-‖y‖^2)
      have hb : 0≤b := Real.sqrt_nonneg _
      have hb2 : b^2+‖y‖^2=1 := by
        unfold b
        rw [Real.sq_sqrt (by nlinarith [norm_nonneg y])]
        ring
      have hzupper := le_top_of_mem K HW.1 hx
      change -b≤z at hzlower
      change z^2+‖y‖^2≤(1+h)^2
      by_cases hneg : z≤0
      · nlinarith [mul_nonneg (show 0≤b+z by linarith) (show 0≤b-z by linarith)]
      · have hz0 : 0≤z := le_of_lt (lt_of_not_ge hneg)
        by_cases hyR : ‖y‖≤R
        · have he := HW.2.2.2.1 y hyR
          change top K y=1+h-q*‖y‖ at he
          rw [he] at hzupper
          have hSq := pow_le_pow_left₀ hz0 hzupper 2
          have ha : (1+h-q*R)^2+R^2=1 := by
            change (1+h-coneSlope c h*coneRootRadius c h)^2+coneRootRadius c h^2=1
            rw [hjoin]
            linarith [hunit]
          have hRpos : 0<R := hR
          have hlin : (1+q^2)*R≤2*(1+h)*q := by
            by_contra! hbad
            have hm := mul_lt_mul_of_pos_right hbad hRpos
            nlinarith only [ha,hm,hh,sq_nonneg h]
          have hn : (1+h-q*‖y‖)^2+‖y‖^2≤(1+h)^2 := by
            have hm := mul_le_mul_of_nonneg_left hyR (show 0≤1+q^2 by positivity)
            have hp := mul_le_mul_of_nonneg_right (hm.trans hlin) (norm_nonneg y)
            nlinarith only [hp]
          linarith only [hSq,hn]
        · have he := HW.2.2.2.2.1 y (le_of_not_ge hyR) hy
          change top K y=b at he
          rw [he] at hzupper
          nlinarith [pow_le_pow_left₀ hz0 hzupper 2]
    · have hye : ‖y‖=1 := le_antisymm hyn (le_of_not_gt hy)
      have hz := rounded_boundary_vertical_zero (inv_pos.mpr hS) hye hx.1
      change z^2+‖y‖^2≤(1+h)^2
      rw [hz,hye]
      nlinarith
end OutwardTopGraph
#print axioms OutwardTopGraph.eventually_cone_witness_annulus
