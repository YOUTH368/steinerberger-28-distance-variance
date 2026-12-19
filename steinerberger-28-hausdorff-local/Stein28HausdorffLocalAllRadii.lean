import Stein28ActualLocalAnnulus
import GeFiveGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Measure.Support

/- SPDX-License-Identifier: MIT -/

open Set Metric
namespace Stein28Hausdorff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A convex compact set Hausdorff-close to a unit ball is sandwiched
between the corresponding concentric balls. -/
theorem hausdorff_ball_sandwich {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) (hcv : Convex ℝ K) {h : ℝ} 
    (hD : hausdorffDist K (closedBall (0 : E) 1) < h) :
    closedBall (0 : E) (1-h) ⊆ K ∧ K ⊆ closedBall (0 : E) (1+h) := by
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hne
    (show (closedBall (0 : E) 1).Nonempty from ⟨0, by simp⟩)
    hK.isBounded isBounded_closedBall
  constructor
  · intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    by_contra hnot
    obtain ⟨v, hv, hproj⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hcv x
    have hsep := (norm_eq_iInf_iff_real_inner_le_zero hcv hv).mp hproj
    let w : E := x-v
    have hw : w ≠ 0 := fun hw => hnot ((sub_eq_zero.mp hw).symm ▸ hv)
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : E := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, hwpos.ne']
    have hxu : x + h • u ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall, dist_zero_right]
      have hpos := hausdorffDist_nonneg.trans_lt hD
      calc
        ‖x+h • u‖ ≤ ‖x‖ + ‖h • u‖ := norm_add_le _ _
        _ ≤ 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hu]; linarith
    obtain ⟨y, hy, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt' hxu hD hfin
    have hsep' := hsep y hy
    have hlin : inner ℝ w (x + h • u - y) =
        inner ℝ w w - inner ℝ w (y-v) + h * ‖w‖ := by
      have heq : x + h • u - y = w - (y-v) + h • u := by dsimp [w]; abel
      rw [heq, inner_add_right, inner_sub_right, real_inner_smul_right]
      have hwu : inner ℝ w u = ‖w‖ := by
        dsimp [u]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      rw [hwu]
    have hCS : inner ℝ w (x+h • u-y) ≤ ‖w‖ * ‖x+h • u-y‖ :=
      real_inner_le_norm _ _
    have hdist' : ‖x+h • u-y‖ < h := by
      rw [dist_comm, dist_eq_norm] at hdist
      exact hdist
    have hl : inner ℝ w (x+h • u-y) ≥ h * ‖w‖ := by
      rw [hlin, real_inner_self_eq_norm_sq]
      change inner ℝ w (y-v) ≤ 0 at hsep'
      nlinarith [sq_nonneg ‖w‖]
    have hstrict := mul_lt_mul_of_pos_left hdist' hwpos
    rw [mul_comm ‖w‖ h] at hstrict
    exact (not_lt_of_ge hl) (hCS.trans_lt hstrict)
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt hx hD hfin
    rw [mem_closedBall, dist_zero_right] at hy ⊢
    calc
      ‖x‖ ≤ dist x y + ‖y‖ := by simpa only [dist_zero_right] using dist_triangle x y 0
      _ ≤ 1+h := by linarith

#print axioms hausdorff_ball_sandwich
end Stein28Hausdorff

/- SPDX-License-Identifier: MIT -/

open Set Metric MeasureTheory
open scoped ENNReal
open Stein28ActualLocal
namespace Stein28Hausdorff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The centroid is controlled just by the mass outside the known concentric core. -/
theorem norm_centroid_le_shell {K : Set E} (hK : IsCompact K)
    (hV : volume K = volume (ball (0 : E) 1)) {h : ℝ} (hh' : h < 1)
    (hin : ball (0 : E) (1-h) ⊆ K) (hout : K ⊆ closedBall (0 : E) (1+h)) :
    let μ := (localCap E) • (volume : Measure E).restrict K
    ‖∫ x : E, x ∂μ‖ ≤ (1+h) * (1-(1-h)^Module.finrank ℝ E) := by
  intro μ
  let I := ball (0 : E) (1-h)
  let ω : Measure E := (localCap E) • volume
  have hμ : μ = ω.restrict K := by exact (Measure.restrict_smul _ _ _).symm
  have hr : μ.restrict I = ω.restrict I := by
    rw [hμ, Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hin]
  let : IsProbabilityMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ, Measure.smul_apply, hV, smul_eq_mul, localCap]
    exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne⟩
  let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hinv : Measure.map L (ω.restrict I) = ω.restrict I := by
    have hL := L.continuous.measurable
    have hvol : ω.map L = ω := by
      dsimp [ω]
      rw [Measure.map_smul, L.measurePreserving.map_eq]
    ext S hS
    rw [Measure.map_apply hL hS, Measure.restrict_apply (hL hS), Measure.restrict_apply hS]
    nth_rw 2 [← hvol]
    rw [Measure.map_apply hL (hS.inter measurableSet_ball)]
    congr 1
    ext z
    simp [I, L, mem_ball, dist_zero_right]
  have hzero : (∫ x : E in I, x ∂μ) = 0 := by
    rw [hr]
    have He := congrArg (fun m : Measure E => ∫ x : E, x ∂m) hinv
    rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop)] at He
    change (∫ x : E, -x ∂ω.restrict I) = _ at He
    rw [integral_neg, neg_eq_iff_add_eq_zero] at He
    exact (smul_eq_zero.mp (show (2:ℝ) • (∫ x : E, x ∂ω.restrict I) = 0 by
      simpa only [two_smul] using He)).resolve_left (by norm_num)
  have hInt : Integrable (fun x : E => x) μ := by
    rw [hμ, Measure.restrict_smul]
    exact (continuous_id.continuousOn.integrableOn_compact hK).smul_measure
      (ENNReal.inv_ne_top.mpr (measure_ball_pos _ _ zero_lt_one).ne')
  have hMass : μ.real I = (1-h)^Module.finrank ℝ E := by
    have hm : μ I = ω I := by
      rw [hμ, Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hin]
    rw [measureReal_def, hm, show ω I = (localCap E) * volume I from rfl,
      show I = ball (0 : E) (1-h) from rfl, VarianceDGeFive.volume_ball_scale (by linarith), localCap]
    rw [show ((volume : Measure E) (ball (0 : E) 1))⁻¹ *
        (ENNReal.ofReal ((1-h)^Module.finrank ℝ E) * volume (ball (0 : E) 1)) =
        ENNReal.ofReal ((1-h)^Module.finrank ℝ E) *
          (((volume : Measure E) (ball (0 : E) 1))⁻¹ * volume (ball (0 : E) 1)) by ac_rfl]
    rw [ENNReal.inv_mul_cancel (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne,
      mul_one, ENNReal.toReal_ofReal (by positivity)]
  have hMc := measureReal_add_measureReal_compl (μ := μ) (s := I) measurableSet_ball
  rw [probReal_univ, hMass] at hMc
  rw [← integral_add_compl (μ := μ) (s := I) measurableSet_ball hInt, hzero, zero_add,
    ← show μ.real Iᶜ = 1-(1-h)^Module.finrank ℝ E by linarith]
  apply norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top μ _)
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ K by rw [hμ]; exact ae_restrict_mem hK.isClosed.measurableSet]
    with x hx _
  exact (mem_closedBall_zero_iff.mp (hout hx))

#print axioms norm_centroid_le_shell
end Stein28Hausdorff

/- SPDX-License-Identifier: MIT -/

open MeasureTheory Set Metric
open scoped ENNReal
open VarianceCut Stein28ActualMargin Stein28ActualLocal

namespace Stein28ActualLocalRegions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A concrete fixed-volume region version. No convexity or smoothness is
assumed; the region is centered and lies between the two concentric balls.
If its uniform law differs from the uniform ball law, its variance is
strictly greater. -/
theorem strict_local_ball_variance_regions :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ K : Set E, MeasurableSet K → volume K = volume (ball (0 : E) 1) →
        ball (0 : E) (1-δ) ⊆ K → K ⊆ closedBall (0 : E) (1+δ) →
        let μ := (localCap E) • (volume : Measure E).restrict K
        (∫ x : E, x ∂μ) = 0 → μ ≠ ballProb E →
        pairDistanceVariance (ballProb E) < pairDistanceVariance μ := by
  obtain ⟨δ, η, hδ, hδ', hη, H⟩ := local_annular_ball_variance (E := E)
  refine ⟨δ, hδ, hδ', ?_⟩
  intro K hK hV hInner hOuter μ hcenter hne
  have hP : IsProbabilityMeasure μ := ⟨by
    change ((localCap E) • (volume : Measure E).restrict K) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, hV, smul_eq_mul, localCap]
    exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne⟩
  let _ := hP
  have hI : Integrable (fun x : E => ‖x‖^2) μ := by
    have hR := (show Continuous (fun x : E => ‖x‖^2) by fun_prop).continuousOn.integrableOn_compact (μ := (volume : Measure E))
      (isCompact_closedBall (0 : E) (1+δ))
    have hh : (localCap E) ≠ ∞ := ENNReal.inv_ne_top.mpr (measure_ball_pos _ _ zero_lt_one).ne'
    exact (hR.mono_set hOuter).smul_measure hh
  have hCap : μ ≤ (localCap E) • (volume : Measure E) := by
    change (localCap E) • ((volume : Measure E).restrict K) ≤ _
    rw [← Measure.restrict_smul]
    exact Measure.restrict_le_self
  have hLaw : CenteredCappedLaw (localCap E) μ := ⟨hP, hCap, hI, hcenter⟩
  have hcoreEq : μ (ball (0 : E) (1-δ)) = (ballProb E) (ball (0 : E) (1-δ)) := by
    let I := ball (0 : E) (1-δ)
    have hSub : I ⊆ ball (0 : E) 1 := ball_subset_ball (by linarith)
    change ((localCap E) • volume.restrict K) I = (ballProb E) I
    rw [ballProb, localCap, Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply measurableSet_ball, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr hInner, inter_eq_left.mpr hSub]
  have houtZero : μ (closedBall (0 : E) (1+δ))ᶜ = 0 := by
    change ((localCap E) • volume.restrict K) (closedBall (0 : E) (1+δ))ᶜ = 0
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_closedBall.compl]
    have hInter : (closedBall (0 : E) (1+δ))ᶜ ∩ K = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 (fun x hx => hx.1 (hOuter hx.2))
    rw [hInter, measure_empty, smul_zero]
  obtain ⟨Hbound, Hpos⟩ := H μ hLaw hcoreEq houtZero
  exact sub_pos.1 ((mul_pos hη (Hpos hne)).trans_le Hbound)

#print axioms strict_local_ball_variance_regions

end Stein28ActualLocalRegions
namespace Stein28Hausdorff

open MeasureTheory Set Metric VarianceCut Stein28ActualMargin Stein28ActualLocal
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The uniform unit ball is a strict Hausdorff-local minimum of actual
pair-distance variance among equal-volume compact convex bodies, modulo translation. -/
theorem strict_hausdorff_local_ball_variance :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set E, IsCompact K → Convex ℝ K →
      volume K = volume (ball (0 : E) 1) →
      hausdorffDist K (closedBall (0 : E) 1) < ε →
      (∀ z : E, K ≠ closedBall z 1) →
      pairDistanceVariance (ballProb E) <
        pairDistanceVariance ((localCap E) • (volume : Measure E).restrict K) := by
  obtain ⟨δ, hδ, hδ', H⟩ := Stein28ActualLocalRegions.strict_local_ball_variance_regions (E := E)
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 ≤ d := by unfold d; positivity
  let ε := δ / (1+2*d)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hεδ : ε ≤ δ := (div_le_iff₀ (by positivity : 0 < 1+2*d)).2
    (by nlinarith)
  refine ⟨ε,hε,?_⟩
  intro K hK hcv hV hDist hNoBall
  have hne : K.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    rw [he,measure_empty] at hV
    exact (measure_ball_pos (volume : Measure E) 0 zero_lt_one).ne' hV.symm
  obtain ⟨hinner, houter⟩ := hausdorff_ball_sandwich hK hne hcv hDist
  have hi := (ball_subset_closedBall.trans hinner)
  let ω : Measure E := (localCap E) • volume
  let μ := ω.restrict K
  have hμ : μ = (localCap E) • (volume : Measure E).restrict K := Measure.restrict_smul _ _ _
  have hPK : IsProbabilityMeasure μ := ⟨by
    rw [hμ, Measure.smul_apply, Measure.restrict_apply_univ, hV, smul_eq_mul, localCap]
    exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne⟩
  let _ := hPK
  let m : E := ∫ x : E, x ∂μ
  have hCent : ‖m‖ ≤ (1+ε) * (1-(1-ε)^Module.finrank ℝ E) := by
    simpa only [m,hμ] using norm_centroid_le_shell hK hV (by linarith) hi houter
  have hPow := one_add_mul_sub_le_pow (show -1 ≤ 1-ε by linarith) (Module.finrank ℝ E)
  have hCore : 1-(1-ε)^Module.finrank ℝ E ≤ d*ε := by
    change 1-(1-ε)^Module.finrank ℝ E ≤ (Module.finrank ℝ E : ℝ)*ε
    linarith
  have hm : ‖m‖ ≤ 2*d*ε := calc
    ‖m‖ ≤ (1+ε) * (d*ε) := hCent.trans (mul_le_mul_of_nonneg_left hCore (by positivity))
    _ ≤ 2*d*ε := by
      have ht := mul_le_mul_of_nonneg_right (show 1+ε ≤ 2 by linarith) (mul_nonneg hd hε.le)
      simpa only [mul_assoc] using ht
  have hδe : (1+2*d)*ε = δ := by
    dsimp [ε]
    field_simp
  have hmargin : ε + ‖m‖ ≤ δ := by linarith
  let e : E ≃ᵐ E := (Homeomorph.addRight (-m) : E ≃ₜ E).toMeasurableEquiv
  let A := e '' K
  have htrans : ∀ x : E, e x = x-m := fun x => by simp [e,sub_eq_add_neg]
  have hA : IsCompact A := hK.image (continuous_id.add continuous_const)
  have hAc : Convex ℝ A := by
    change Convex ℝ ((fun x : E => x + -m) '' K)
    simpa only [add_comm] using hcv.translate (-m)
  have hinA : ball (0 : E) (1-δ) ⊆ A := by
    intro x hx
    refine ⟨x+m,hinner ?_,?_⟩
    · rw [mem_closedBall,dist_zero_right]
      rw [mem_ball,dist_zero_right] at hx
      exact (norm_add_le x m).trans (by linarith)
    · rw [htrans]
      abel
  have houtA : A ⊆ closedBall (0 : E) (1+δ) := by
    rintro x ⟨y,hy,rfl⟩
    rw [htrans,mem_closedBall,dist_zero_right]
    have hy' := houter hy
    rw [mem_closedBall,dist_zero_right] at hy'
    exact (norm_sub_le y m).trans (by linarith)
  have hmapω : MeasurePreserving e ω ω := by
    refine ⟨e.measurable,?_⟩
    change ω.map (· + -m) = ω
    dsimp [ω]
    rw [Measure.map_smul,map_add_right_eq_self]
  have hmapV : MeasurePreserving e (volume : Measure E) volume :=
    ⟨e.measurable,map_add_right_eq_self _ _⟩
  have hVA : volume A = volume (ball (0 : E) 1) := by
    rw [← Measure.restrict_apply_univ,
      ← (hmapV.restrict_image_emb e.measurableEmbedding K).map_eq,
      Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, hV]
  have hmap : μ.map e = ω.restrict A :=
    (hmapω.restrict_image_emb e.measurableEmbedding K).map_eq
  have hAI : (∫ x : E, x ∂μ.map e) = 0 := by
    rw [e.measurableEmbedding.integral_map]
    simp_rw [htrans]
    have hInt : Integrable (fun x : E => x) μ := by
      rw [hμ]
      exact (continuous_id.continuousOn.integrableOn_compact hK).smul_measure
        (ENNReal.inv_ne_top.mpr (measure_ball_pos _ _ zero_lt_one).ne')
    rw [integral_sub hInt (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self m
  have hNorm : ∀ x y : E, ‖e x - e y‖ = ‖x-y‖ := by
    intro x y
    rw [htrans,htrans,sub_sub_sub_cancel_right]
  have hDistEq : pairDistanceVariance (μ.map e) = pairDistanceVariance μ := by
    have hp : ∀ n : ℕ, (∫ p : E×E, ‖p.1 - p.2‖^n ∂(μ.map e).prod (μ.map e)) =
        ∫ p : E×E, ‖p.1 - p.2‖^n ∂μ.prod μ := by
      intro n
      rw [Measure.map_prod_map _ _ e.measurable e.measurable,
        (e.measurableEmbedding.prodMap e.measurableEmbedding).integral_map]
      change (∫ p : E×E, ‖e p.1 - e p.2‖^n ∂μ.prod μ) = _
      simp_rw [hNorm]
    unfold pairDistanceVariance innerSpaceMean
    rw [hp 2,show (∫ p : E×E, ‖p.1 - p.2‖ ∂(μ.map e).prod (μ.map e)) =
        ∫ p : E×E, ‖p.1 - p.2‖ ∂μ.prod μ by simpa only [pow_one] using hp 1]
  have hAne : μ.map e ≠ ballProb E := by
    intro he
    let : ω.IsOpenPosMeasure := (volume : Measure E).isOpenPosMeasure_smul
      (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne)
    have hAint : (interior A).Nonempty := by
      refine ⟨0,(interior_maximal hinA isOpen_ball) ?_⟩
      simp [mem_ball,show 0 < 1-δ by linarith]
    have hSA : (ω.restrict A).support = A := by
      apply subset_antisymm
      · exact (Measure.support_restrict_subset.trans Set.inter_subset_left).trans
          (hA.isClosed.closure_eq.subset)
      · have hclosure : closure (interior A) = A :=
          (hAc.closure_interior_eq_closure_of_nonempty_interior hAint).trans hA.isClosed.closure_eq
        have hs : closure (interior A) ⊆ (ω.restrict A).support := by
          apply closure_minimal _ Measure.isClosed_support
          intro x hx
          exact Measure.interior_inter_support ⟨hx,by rw [Measure.support_eq_univ]; trivial⟩
        rwa [hclosure] at hs
    have hSB : (ω.restrict (ball (0 : E) 1)).support = closedBall (0 : E) 1 := by
      have hclosure : closure (ball (0 : E) 1) = closedBall 0 1 := closure_ball _ (by norm_num)
      rw [← hclosure]
      apply subset_antisymm
      · exact Measure.support_restrict_subset.trans Set.inter_subset_left
      · apply closure_minimal _ Measure.isClosed_support
        intro x hx
        exact Measure.interior_inter_support
          ⟨by rwa [isOpen_ball.interior_eq],by rw [Measure.support_eq_univ]; trivial⟩
    rw [hmap,show ballProb E = ω.restrict (ball (0 : E) 1) by
      rw [ballProb,← Measure.restrict_smul]; rfl] at he
    have hAeq : A = closedBall (0 : E) 1 := by rw [← hSA,he,hSB]
    apply hNoBall m
    ext x
    have hmem : x ∈ K ↔ e x ∈ A := (e.injective.mem_set_image).symm
    rw [hmem,hAeq,htrans,mem_closedBall,mem_closedBall,dist_zero_right,dist_eq_norm]
  rw [hmap, Measure.restrict_smul] at hAI hAne hDistEq
  rw [← hμ,← hDistEq]
  exact H A hA.isClosed.measurableSet hVA hinA houtA hAI hAne

#print axioms strict_hausdorff_local_ball_variance
end Stein28Hausdorff

/- SPDX-License-Identifier: MIT -/
namespace Stein28Hausdorff

open MeasureTheory Set Metric VarianceCut Stein28ActualMargin Stein28ActualLocal
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
/-- Pair-distance variance transforms by the squared factor of a similarity. -/
theorem pair_variance_of_similarity (μ : Measure E) [SFinite μ] (e : E ≃ᵐ E) {c : ℝ}
    (he : ∀ x y : E, ‖e x-e y‖ = c * ‖x-y‖) :
    pairDistanceVariance (μ.map e) = c^2 * pairDistanceVariance μ := by
  have hp (n : ℕ) : (∫ p : E×E, ‖p.1-p.2‖^n ∂(μ.map e).prod (μ.map e)) =
      c^n * ∫ p : E×E, ‖p.1-p.2‖^n ∂μ.prod μ := by
    rw [Measure.map_prod_map _ _ e.measurable e.measurable,
      (e.measurableEmbedding.prodMap e.measurableEmbedding).integral_map]
    change (∫ p : E×E, ‖e p.1-e p.2‖^n ∂μ.prod μ) = _
    simp_rw [he, mul_pow, MeasureTheory.integral_const_mul]
  unfold pairDistanceVariance innerSpaceMean
  rw [hp 2, show (∫ p : E×E, ‖p.1-p.2‖ ∂(μ.map e).prod (μ.map e)) =
      c * ∫ p : E×E, ‖p.1-p.2‖ ∂μ.prod μ by simpa only [pow_one] using hp 1]
  ring

/-- Strict Hausdorff-local minimality for balls of every positive radius and
every reference center, among equal-volume compact convex competitors. The
neighborhood radius is a dimension/space-dependent positive factor times
the reference-ball radius. The only excluded competitors are translates
of the reference ball, which have equal variance by translation invariance. -/
theorem strict_hausdorff_local_ball_variance_all_radii :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : E) (r : ℝ), 0 < r →
      ∀ K : Set E, IsCompact K → Convex ℝ K →
      volume K = volume (ball z r) →
      hausdorffDist K (closedBall z r) < r*ε →
      (∀ b : E, K ≠ closedBall b r) →
      let a := ((volume : Measure E) (ball z r))⁻¹
      pairDistanceVariance (a • (volume : Measure E).restrict (ball z r)) <
        pairDistanceVariance (a • (volume : Measure E).restrict K) := by
  obtain ⟨ε,hε,H⟩ := strict_hausdorff_local_ball_variance (E := E)
  refine ⟨ε,hε,?_⟩
  intro z r hr K hK hc hV hDist hNo a
  let B := ball z r
  let D := closedBall z r
  let T : E ≃ₜ E := Homeomorph.addRight (-z)
  let S : E ≃ₜ E := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')
  let e : E ≃ᵐ E := (T.trans S).toMeasurableEquiv
  let A := e '' K
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr
  have he (x : E) : e x = r⁻¹ • (x-z) := by
    change r⁻¹ • (x + -z) = _
    rw [sub_eq_add_neg]
  have hsim (x y : E) : ‖e x-e y‖ = r⁻¹ * ‖x-y‖ := by
    rw [he,he,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hinv]
  have hsimd (x y : E) : dist (e x) (e y) = r⁻¹ * dist x y := by
    simpa only [dist_eq_norm] using hsim x y
  have hcenter : e z = 0 := by rw [he,sub_self,smul_zero]
  have horad (x : E) : dist (e x) 0 = r⁻¹ * dist x z := by rw [← hcenter,hsimd]
  have hmapB : e '' B = ball 0 1 := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [e.injective.mem_set_image]
    change dist y z < r ↔ dist (e y) 0 < 1
    rw [horad,← inv_mul_cancel₀ hr.ne',mul_lt_mul_iff_of_pos_left hinv]
  have hmapD : e '' D = closedBall 0 1 := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [e.injective.mem_set_image]
    change dist y z ≤ r ↔ dist (e y) 0 ≤ 1
    rw [horad,← inv_mul_cancel₀ hr.ne',mul_le_mul_iff_of_pos_left hinv]
  have hA : IsCompact A := hK.image (T.trans S).continuous
  have hAc : Convex ℝ A := by
    have hs : Convex ℝ (T '' K) := by
      change Convex ℝ ((fun x : E => x + -z) '' K)
      simpa only [add_comm] using hc.translate (-z)
    have hSm := hs.linear_image (r⁻¹ • (LinearMap.id : E →ₗ[ℝ] E))
    change Convex ℝ ((S ∘ T) '' K)
    rw [Set.image_comp]
    exact hSm
  have hKne : K.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hk
    rw [hk,measure_empty] at hV
    exact (measure_ball_pos _ _ hr).ne' hV.symm
  have hDne : D.Nonempty := ⟨z,by simp [D,hr.le]⟩
  have hDfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hKne hDne hK.isBounded isBounded_closedBall
  have hDist' : hausdorffDist A (closedBall (0:E) 1) < ε := by
    have hex : ∃ t : ℝ, hausdorffDist K D < t ∧ t < r*ε := exists_between hDist
    obtain ⟨t,ht,ht'⟩ := hex
    have ht₀ : 0 < t := hausdorffDist_nonneg.trans_lt ht
    rw [← hmapD]
    refine (hausdorffDist_le_of_mem_dist (mul_nonneg hinv.le ht₀.le) ?_ ?_).trans_lt ?_
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hx ht hDfin
      exact ⟨e y,⟨y,hy,rfl⟩, by rw [hsimd]; exact mul_le_mul_of_nonneg_left hd.le hinv.le⟩
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hy ht hDfin
      exact ⟨e x,⟨x,hx,rfl⟩, by rw [hsimd, dist_comm y x]; exact mul_le_mul_of_nonneg_left hd.le hinv.le⟩
    · calc
        r⁻¹*t < r⁻¹*(r*ε) := mul_lt_mul_of_pos_left ht' hinv
        _ = ε := by rw [← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  have hNo' (b : E) : A ≠ closedBall b 1 := by
    intro hAb
    obtain ⟨y,rfl⟩ := e.surjective b
    apply hNo y
    ext x
    have hx : x ∈ K ↔ e x ∈ A := e.injective.mem_set_image.symm
    rw [hx,hAb,mem_closedBall,mem_closedBall,hsimd,← inv_mul_cancel₀ hr.ne',
      mul_le_mul_iff_of_pos_left hinv]
  let q : ℝ≥0∞ := ENNReal.ofReal (r^Module.finrank ℝ E)
  have hq0 : q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have hqt : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hVolMap : (volume : Measure E).map e = q • volume := by
    change (volume : Measure E).map (S ∘ T) = q • volume
    rw [← Measure.map_map S.continuous.measurable T.continuous.measurable]
    change ((volume : Measure E).map (· + -z)).map (fun x : E => r⁻¹ • x) = _
    rw [map_add_right_eq_self, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
      inv_pow,inv_inv,abs_of_pos (pow_pos hr _)]
  have hSetMass (U : Set E) (hU : MeasurableSet (e '' U)) :
      q * (volume : Measure E) (e '' U) = volume U := by
    rw [← smul_eq_mul,← Measure.smul_apply,← hVolMap,
      Measure.map_apply e.measurable hU,preimage_image_eq _ e.injective]
  have hBallMass : q * (volume : Measure E) (ball 0 1) = volume B := by
    simpa only [hmapB] using hSetMass B (by rw [hmapB]; exact measurableSet_ball)
  have hAK : volume A = (volume : Measure E) (ball 0 1) := by
    have hM := hSetMass K hA.isClosed.measurableSet
    rw [hV,← hBallMass] at hM
    exact (ENNReal.mul_right_inj hq0 hqt).mp hM
  have hCap : a * q = localCap E := by
    change ((volume : Measure E) B)⁻¹ * q = _
    rw [← hBallMass, ENNReal.mul_inv (Or.inl hq0) (Or.inl hqt),
      mul_comm q⁻¹, mul_assoc, ENNReal.inv_mul_cancel hq0 hqt, mul_one, localCap]
  have hNormal (U : Set E) :
      ((a • (volume : Measure E).restrict U).map e) =
      (localCap E) • (volume : Measure E).restrict (e '' U) := by
    have hpre : e ⁻¹' (e '' U) = U := preimage_image_eq _ e.injective
    calc
      ((a • (volume : Measure E).restrict U).map e) =
          ((a • (volume : Measure E)).map e).restrict (e '' U) := by
        rw [e.measurableEmbedding.restrict_map, hpre, Measure.restrict_smul]
      _ = _ := by rw [Measure.map_smul,hVolMap,smul_smul,hCap,Measure.restrict_smul]
  have h := H A hA hAc hAK hDist' hNo'
  have hBK := hNormal B
  rw [hmapB,← show ballProb E = (localCap E) • (volume : Measure E).restrict (ball 0 1) from rfl]
    at hBK
  have hMassProb (U : Set E) (hU : volume U = volume B) :
      IsProbabilityMeasure (a • (volume : Measure E).restrict U) := ⟨by
    rw [Measure.smul_apply,Measure.restrict_apply_univ,hU,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne⟩
  let _ := hMassProb B rfl
  let _ := hMassProb K hV
  rw [← hBK,← hNormal K,
    pair_variance_of_similarity _ e hsim,pair_variance_of_similarity _ e hsim] at h
  exact (mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hinv)).mp h

#print axioms strict_hausdorff_local_ball_variance_all_radii
end Stein28Hausdorff
