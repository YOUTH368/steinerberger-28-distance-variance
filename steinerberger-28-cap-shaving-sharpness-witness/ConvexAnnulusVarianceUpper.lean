/- SPDX-License-Identifier: MIT -/
import DistanceEnergySupport
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolarSharp
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A uniform first-order energy upper estimate for annulus perturbations of
the centered unit ball. No convexity is needed for the upper estimate. -/
theorem annulus_variance_difference_abs_le (K : Set E) (hK : MeasurableSet K)
    (hd : 0<Module.finrank ℝ E) (h : ℝ) (hh : 0<h) (hh1 : h≤1/2)
    (hInner : closedBall (0:E) (1-h) ⊆ K)
    (hOuter : K⊆closedBall (0:E) (1+h/2))
    (hV : (volume : Measure E) K=(volume : Measure E) (closedBall (0:E) 1))
    (hcent : (∫ x : E, x ∂normalizedVolume K)=0)
    (hsmall : (volume : Measure E).real (closedBall (0:E) 1\K)/
      (volume : Measure E).real (closedBall (0:E) 1)≤h/4) :
    |pairDistanceVariance (normalizedVolume K)-
      pairDistanceVariance (normalizedVolume (closedBall (0:E) 1))| ≤
      56*h*((volume : Measure E).real (closedBall (0:E) 1\K)/
        (volume : Measure E).real (closedBall (0:E) 1)) := by
  let B := closedBall (0:E) 1
  let μ := (volume : Measure E)
  let P := uniformRestriction μ K
  let Q := uniformRestriction μ B
  let δ := μ.real (B\K)/μ.real B
  have hδ0 : 0≤δ := div_nonneg measureReal_nonneg measureReal_nonneg
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hKfin : μ K≠∞ := hV.trans_ne hBfin
  have hBpos : μ B≠0 := (measure_closedBall_pos μ (0:E) zero_lt_one).ne'
  let _ : IsProbabilityMeasure P := uniformRestriction_probability μ K (hV.trans_ne hBpos) hKfin
  let _ : IsProbabilityMeasure Q := uniformRestriction_probability μ B hBpos hBfin
  let _ : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hKfin
  let _ : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hBfin
  have hK2 : K⊆closedBall (0:E) 2 := hOuter.trans (closedBall_subset_closedBall (by linarith))
  have hB2 : B⊆closedBall (0:E) 2 := closedBall_subset_closedBall (by norm_num)
  have hraw (S : Set E) (hS : MeasurableSet S) (hs : S⊆closedBall (0:E) 2)
      [IsFiniteMeasure (μ.restrict S)] :
      Integrable (fun z : E => ‖z‖) (μ.restrict S) ∧
        Integrable (fun z : E => ‖z‖^2) (μ.restrict S) := by
    constructor
    · apply Integrable.of_bound (by fun_prop) 2
      filter_upwards [ae_restrict_mem hS] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      simpa only [mem_closedBall,dist_zero_right] using hs hz
    · apply Integrable.of_bound (by fun_prop) 4
      filter_upwards [ae_restrict_mem hS] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hn : ‖z‖≤2 := by simpa only [mem_closedBall,dist_zero_right] using hs hz
      norm_num at *
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2]
  obtain ⟨hiK,h2K⟩ := hraw K hK hK2
  obtain ⟨hiB,h2B⟩ := hraw B hB hB2
  have hiP : Integrable (fun z : E => ‖z‖) P := hiK.smul_measure (ENNReal.inv_ne_top.mpr (hV.trans_ne hBpos))
  have h2P : Integrable (fun z : E => ‖z‖^2) P := h2K.smul_measure (ENNReal.inv_ne_top.mpr (hV.trans_ne hBpos))
  have hiQ : Integrable (fun z : E => ‖z‖) Q := hiB.smul_measure (ENNReal.inv_ne_top.mpr hBpos)
  have h2Q : Integrable (fun z : E => ‖z‖^2) Q := h2B.smul_measure (ENNReal.inv_ne_top.mpr hBpos)
  have hAnn (z : E) (hz : z∈(K\B)∪(B\K)) : 1-h≤‖z‖ ∧ ‖z‖≤1+h/2 := by
    rcases hz with hz|hz
    · have hzn : 1<‖z‖ := by
        have hn : z∉closedBall (0:E) 1 := hz.2
        simpa only [mem_closedBall,dist_zero_right,not_le] using hn
      exact ⟨by linarith,by simpa only [mem_closedBall,dist_zero_right] using hOuter hz.1⟩
    · have hzN : ‖z‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using (show z∈closedBall (0:E) 1 from hz.1)
      have hzn : 1-h<‖z‖ := by
        by_contra! hn
        exact hz.2 (hInner (by simpa only [mem_closedBall,dist_zero_right] using hn))
      exact ⟨hzn.le,by linarith⟩
  have hMbound (x : E) (hx : x∈(K\B)∪(B\K)) :
      |‖x‖^2-1|≤2*h := by
    obtain ⟨hl,hu⟩ := hAnn x hx
    have hlow := pow_le_pow_left₀ (show 0≤1-h by linarith) hl 2
    have hhigh := pow_le_pow_left₀ (norm_nonneg x) hu 2
    have hprod := mul_nonneg hh.le (show 0≤2-h by linarith)
    apply abs_le.mpr
    constructor <;> nlinarith only [hlow,hhigh,hprod,sq_nonneg h]
  have hMom := uniformRestriction_exchange_abs_le μ K B hK hB hV hBpos hBfin
    (fun z : E => ‖z‖^2) h2K h2B 1 (2*h) (by positivity)
    (fun z hz => hMbound z (Or.inl hz)) (fun z hz => hMbound z (Or.inr hz))
  let mP := ∫ z : E, ‖z‖^2 ∂P
  let mQ := ∫ z : E, ‖z‖^2 ∂Q
  have hMom' : |mP-mQ|≤4*h*δ := by
    change |mP-mQ|≤2*(2*h)*δ at hMom
    convert hMom using 1; ring
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  obtain ⟨e,he⟩ := exists_norm_eq (E:=E) (show 0≤(1:ℝ) by norm_num)
  have hBase (x : E) (hx : x∈(K\B)∪(B\K)) : |DPotential Q x-DPotential Q e|≤h := by
    obtain ⟨hl,hu⟩ := hAnn x hx
    have hne : x≠0 := by
      intro hn
      rw [hn,norm_zero] at hl
      linarith
    have hp : |DPotential Q x-DPotential Q e|≤|‖x‖-1| :=
      unitBallPotential_radial_displacement_le e x he hne
    exact hp.trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hKernel (x : E) (hx : x∈(K\B)∪(B\K)) (y : E) (hy : y∈(K\B)∪(B\K)) : |‖x-y‖|≤4 := by
    rw [abs_of_nonneg (norm_nonneg _)]
    obtain ⟨_,hu⟩ := hAnn x hx
    obtain ⟨_,hv⟩ := hAnn y hy
    exact (norm_sub_le _ _).trans (by linarith)
  have hMean := uniformRestriction_kernelEnergy_exchange_abs_le μ K B hK hB hV hBpos hBfin
    (fun x y : E => ‖x-y‖)
    (fun x _ => distance_slice_integrable (μ.restrict K) hiK x)
    (fun x _ => distance_slice_integrable (μ.restrict B) hiB x)
    4 (by norm_num) hKernel (DPotential Q e) h hh.le
    (dpotential_integrable (μ.restrict K) P hiK hiP)
    (dpotential_integrable (μ.restrict B) P hiB hiP)
    (dpotential_integrable (μ.restrict K) Q hiK hiQ)
    (dpotential_integrable (μ.restrict B) Q hiB hiQ)
    (dpotential_cross Q P hiQ hiP)
    hBase
  change |(∫ x, DPotential P x ∂P)-(∫ x, DPotential Q x ∂Q)|≤4*h*δ+4*4*δ^2 at hMean
  rw [dpotential_mean P hiP,dpotential_mean Q hiQ] at hMean
  have hδsmall : δ≤h/4 := hsmall
  have hMean' : |DMean P-DMean Q|≤8*h*δ := by
    refine hMean.trans ?_
    have ht := mul_le_mul_of_nonneg_right hδsmall hδ0
    nlinarith only [ht]
  have hMeanBound (S : Set E) (hS : MeasurableSet S) (R : ℝ) (hRs : S⊆closedBall (0:E) R)
      (Q' : Measure E) [IsProbabilityMeasure Q']
      (hQ' : ∀ᵐ z ∂Q', z∈S) :
      0≤DMean Q' ∧ DMean Q'≤2*R := by
    constructor
    · exact integral_nonneg fun p => norm_nonneg _
    · have hAE : ∀ᵐ p : E×E ∂Q'.prod Q', p.1∈S ∧ p.2∈S :=
        (Measure.ae_prod_iff_ae_ae (show MeasurableSet {p : E×E | p.1∈S ∧ p.2∈S} from
          (hS.preimage measurable_fst).inter (hS.preimage measurable_snd))).mpr (by
          filter_upwards [hQ'] with x hx
          filter_upwards [hQ'] with y hy
          exact ⟨hx,hy⟩)
      have hNorm := norm_integral_le_of_norm_le_const (μ:=Q'.prod Q') (C:=2*R)
        (f:=fun p : E×E => ‖p.1-p.2‖) (by
          filter_upwards [hAE] with p hp
          rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
          have h1 : ‖p.1‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hRs hp.1
          have h2 : ‖p.2‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hRs hp.2
          exact (norm_sub_le _ _).trans (by linarith))
      change ‖DMean Q'‖≤2*R*(Q'.prod Q').real Set.univ at hNorm
      have h0 : 0≤DMean Q' := by unfold DMean; exact integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_eq_abs,abs_of_nonneg h0,probReal_univ,mul_one] at hNorm
      exact hNorm
  have hPk : ∀ᵐ z ∂P,z∈K := normalizedVolume_ae_mem K hK
  have hQb : ∀ᵐ z ∂Q,z∈B := normalizedVolume_ae_mem B hB
  obtain ⟨hMP0,hMP⟩ := hMeanBound K hK 2 hK2 P hPk
  obtain ⟨hMQ0,hMQ⟩ := hMeanBound B hB 1 (Subset.rfl : B⊆B) Q hQb
  have hSum : DMean P+DMean Q≤6 := by linarith
  have hMeanSq : |DMean P^2-DMean Q^2|≤48*h*δ := by
    rw [show DMean P^2-DMean Q^2=(DMean P-DMean Q)*(DMean P+DMean Q) by ring,
      abs_mul,abs_of_nonneg (add_nonneg hMP0 hMQ0)]
    have h := mul_le_mul hMean' hSum (add_nonneg hMP0 hMQ0) (by positivity : 0≤8*h*δ)
    nlinarith only [h]
  have hSqP := centered_distance_pair_square P hiP h2P hcent
  have hSqQ := centered_distance_pair_square Q hiQ h2Q unitBallProb_centroid_zero
  change |pairDistanceVariance P-pairDistanceVariance Q|≤56*h*δ
  unfold pairDistanceVariance
  rw [hSqP,hSqQ]
  change |(2*mP-DMean P^2)-(2*mQ-DMean Q^2)|≤_
  rw [show (2*mP-DMean P^2)-(2*mQ-DMean Q^2)=
    2*(mP-mQ)+ -(DMean P^2-DMean Q^2) by ring]
  calc
    _ ≤ |2*(mP-mQ)|+|-(DMean P^2-DMean Q^2)| := abs_add_le _ _
    _ ≤ 2*(4*h*δ)+48*h*δ := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left hMom' (by norm_num)) hMeanSq
    _ = _ := by ring
#print axioms annulus_variance_difference_abs_le
end ConvexDistancePolarSharp
