import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Star
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open Set Metric MeasureTheory
open scoped ENNReal Pointwise

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Homothetic radial sectors have the expected volume scaling, no smooth coordinate proof needed. -/
theorem volume_sector_smul_closedBall (A : Set E)
    (hA : ∀ (x : E) (t : ℝ), 0 < t → (t • x ∈ A ↔ x ∈ A))
    (R t : ℝ) (ht : 0 < t) :
    volume (A ∩ closedBall (0 : E) (t * R)) =
      ENNReal.ofReal (t ^ Module.finrank ℝ E) * volume (A ∩ closedBall (0 : E) R) := by
  have hset : A ∩ closedBall (0 : E) (t * R) = t • (A ∩ closedBall (0 : E) R) := by
    ext x
    constructor
    · rintro ⟨hxA, hxB⟩
      refine ⟨t⁻¹ • x, ⟨(hA x _ (inv_pos.mpr ht)).2 hxA, ?_⟩, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ht)]
        rw [mem_closedBall, dist_zero_right] at hxB
        calc
          t⁻¹ * ‖x‖ ≤ t⁻¹ * (t * R) := mul_le_mul_of_nonneg_left hxB (inv_nonneg.mpr ht.le)
          _ = R := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      · change t • (t⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
      refine ⟨(hA y t ht).2 hyA, ?_⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      rw [mem_closedBall, dist_zero_right] at hyB
      exact mul_le_mul_of_nonneg_left hyB ht.le
  rw [hset, Measure.addHaar_smul_of_nonneg volume ht.le]

noncomputable def rayDirection (x : E) : E := ‖x‖⁻¹ • x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rayDirection_pos_smul (x : E) (t : ℝ) (ht : 0 < t) :
    rayDirection (t • x) = rayDirection x := by
  unfold rayDirection
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

theorem measurable_rayDirection : Measurable (rayDirection : E → E) := by
  unfold rayDirection
  fun_prop

theorem volume_direction_sector_closedBall (S : Set E) (r : ℝ) (hr : 0 < r) :
    volume (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) *
        volume (rayDirection ⁻¹' S ∩ closedBall (0 : E) 1) := by
  have hcone : ∀ (x : E) (t : ℝ), 0 < t →
      (t • x ∈ rayDirection ⁻¹' S ↔ x ∈ rayDirection ⁻¹' S) := by
    intro x t ht
    exact Eq.to_iff (congrArg (· ∈ S) (rayDirection_pos_smul x t ht))
  simpa using volume_sector_smul_closedBall (rayDirection ⁻¹' S) hcone 1 r hr

/-- Exact CDF of the radius on a directional event under normalized unit-ball volume. -/
theorem cap_unitBall_direction_radius_le (c : ℝ≥0∞) (S : Set E)
    (hS : MeasurableSet S) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ((c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
      (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) *
        ((c • (volume : Measure E)).restrict (closedBall (0 : E) 1)) (rayDirection ⁻¹' S) := by
  have hpre := measurable_rayDirection hS
  rw [Measure.restrict_apply (hpre.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hpre]
  have hsub : rayDirection ⁻¹' S ∩ closedBall (0 : E) r ⊆ closedBall (0 : E) 1 :=
    inter_subset_right.trans (closedBall_subset_closedBall hr1)
  rw [inter_eq_left.mpr hsub]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [volume_direction_sector_closedBall S r hr, mul_left_comm]

end ConvexDistancePolar


#print axioms ConvexDistancePolar.volume_sector_smul_closedBall
#print axioms ConvexDistancePolar.rayDirection_pos_smul
#print axioms ConvexDistancePolar.volume_direction_sector_closedBall
#print axioms ConvexDistancePolar.cap_unitBall_direction_radius_le

namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact independence of ray direction and radius under normalized uniform volume on the unit ball. -/
theorem unitBall_direction_radius_map_prod (c : ℝ≥0∞)
    (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0) :
    μ.map (fun x => (rayDirection x, ‖x‖)) =
      (μ.map rayDirection).prod (μ.map (fun x : E => ‖x‖)) := by
  have hd : Measurable (rayDirection : E → E) := measurable_rayDirection
  have hn : Measurable (fun x : E => ‖x‖) := continuous_norm.measurable
  have hpair : Measurable (fun x : E => (rayDirection x, ‖x‖)) := hd.prodMk hn
  have hcut (r : ℝ) : (fun x : E => ‖x‖) ⁻¹' Iic r = closedBall (0 : E) r := by
    ext x
    simp [dist_zero_right]
  have hfactor (S : Set E) (hS : MeasurableSet S) (r : ℝ) :
      μ (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
        μ (rayDirection ⁻¹' S) * μ (closedBall (0 : E) r) := by
    by_cases hr : 0 < r
    · by_cases hr1 : r ≤ 1
      · have hs := cap_unitBall_direction_radius_le c S hS r hr hr1
        have hu := cap_unitBall_direction_radius_le c (univ : Set E) MeasurableSet.univ r hr hr1
        rw [← hμ] at hs hu
        simp only [preimage_univ, univ_inter, measure_univ, mul_one] at hu
        rw [hs, hu, mul_comm]
      · have hsub : closedBall (0 : E) 1 ⊆ closedBall (0 : E) r :=
          closedBall_subset_closedBall (le_of_not_ge hr1)
        have hball : μ (closedBall (0 : E) r) = 1 := by
          have hmass : μ (closedBall (0 : E) r) = μ univ := by
            rw [hμ, Measure.restrict_apply isClosed_closedBall.measurableSet,
              Measure.restrict_apply_univ, inter_eq_right.mpr hsub]
          rw [hmass, measure_univ]
        have hse : μ (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
            μ (rayDirection ⁻¹' S) := by
          rw [hμ, Measure.restrict_apply ((hd hS).inter isClosed_closedBall.measurableSet),
            Measure.restrict_apply (hd hS), inter_assoc, inter_eq_right.mpr hsub]
        rw [hse, hball, mul_one]
    · have hnull : μ (closedBall (0 : E) r) = 0 := by
        apply le_antisymm _ bot_le
        exact (measure_mono (closedBall_subset_closedBall (le_of_not_gt hr))).trans
          (by simpa using hzero.le)
      have hleft : μ (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) = 0 :=
        le_antisymm ((measure_mono inter_subset_right).trans hnull.le) bot_le
      rw [hleft, hnull, mul_zero]
  apply Measure.ext_prod
  intro S T hS hT
  let ν := (μ.restrict (rayDirection ⁻¹' S)).map (fun x : E => ‖x‖)
  let ξ := μ (rayDirection ⁻¹' S) • μ.map (fun x : E => ‖x‖)
  have hνξ : ν = ξ := by
    apply Measure.ext_of_Iic
    intro r
    dsimp only [ν, ξ]
    rw [Measure.map_apply hn measurableSet_Iic, hcut, Measure.restrict_apply
      isClosed_closedBall.measurableSet, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hn measurableSet_Iic, hcut, inter_comm]
    exact hfactor S hS r
  have hνT := congrArg (fun m : Measure ℝ => m T) hνξ
  dsimp only [ν, ξ] at hνT
  rw [Measure.map_apply hn hT, Measure.restrict_apply (hn hT), Measure.smul_apply,
    smul_eq_mul, Measure.map_apply hn hT, inter_comm] at hνT
  rw [Measure.map_apply hpair (hS.prod hT), Measure.prod_prod,
    Measure.map_apply hd hS, Measure.map_apply hn hT]
  exact hνT

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBall_direction_radius_map_prod

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The normalized radial marginal has the power-law CDF, including both endpoints. -/
theorem unitBall_radius_cdf (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E) (s : ℝ) :
    (μ.map (fun x : E => ‖x‖)) (Iic s) =
      ENNReal.ofReal ((max 0 (min 1 s)) ^ Module.finrank ℝ E) := by
  rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic]
  have hs : (fun x : E => ‖x‖) ⁻¹' Iic s = closedBall (0 : E) s := by
    ext x
    simp [dist_zero_right]
  rw [hs]
  by_cases hp : 0 < s
  · by_cases h1 : s ≤ 1
    · have hu := cap_unitBall_direction_radius_le c (univ : Set E) MeasurableSet.univ s hp h1
      rw [← hμ] at hu
      simpa [min_eq_right h1, max_eq_right hp.le] using hu
    · have hsub : closedBall (0 : E) 1 ⊆ closedBall (0 : E) s :=
        closedBall_subset_closedBall (le_of_not_ge h1)
      have hm : μ (closedBall (0 : E) s) = μ univ := by
        rw [hμ, Measure.restrict_apply isClosed_closedBall.measurableSet,
          Measure.restrict_apply_univ, inter_eq_right.mpr hsub]
      simp [hm, min_eq_left (le_of_not_ge h1)]
  · have hle : s ≤ 0 := le_of_not_gt hp
    have hnull : μ (closedBall (0 : E) s) = 0 := by
      apply le_antisymm _ bot_le
      exact (measure_mono (closedBall_subset_closedBall hle)).trans (by simpa using hzero.le)
    simp [hnull, min_eq_right (hle.trans zero_le_one), max_eq_left hle, hdim.ne']

/-- Truncating the actual ball radius law at r amounts to scaling an independent ball radius by r
and multiplying its law by r to the ambient dimension. -/
theorem unitBall_radius_truncation_smul (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    let ν := μ.map (fun x : E => ‖x‖)
    ν.restrict (Iic r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) •
      ν.map (fun t : ℝ => r * t) := by
  dsimp only
  let ν := μ.map (fun x : E => ‖x‖)
  change ν.restrict (Iic r) = _ • ν.map _
  have hCDF (s : ℝ) := unitBall_radius_cdf c μ hμ hzero hdim s
  rcases hr.eq_or_lt with rfl | hr
  · have hz : ν (Iic 0) = 0 := by
      simpa [hdim.ne'] using hCDF 0
    rw [Measure.restrict_eq_zero.mpr hz, zero_pow hdim.ne', ENNReal.ofReal_zero, zero_smul]
  · apply Measure.ext_of_Iic
    intro s
    have hi : Iic s ∩ Iic r = Iic (min s r) := by
      ext x
      simp
    have hs : (fun t : ℝ => r * t) ⁻¹' Iic s = Iic (s / r) := by
      ext t
      simp only [mem_preimage, mem_Iic]
      rw [le_div_iff₀ hr, mul_comm r t]
    have hm : Measurable (fun t : ℝ => r * t) := measurable_const.mul measurable_id
    rw [Measure.restrict_apply measurableSet_Iic, hi, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hm measurableSet_Iic, hs,
      hCDF, hCDF, ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← mul_pow]
    have hmin : min 1 (min s r) = min s r := min_eq_right ((min_le_right _ _).trans hr1)
    have harg : max 0 (min 1 (min s r)) = r * max 0 (min 1 (s / r)) := by
      rw [hmin, mul_max_of_nonneg _ _ hr.le, mul_zero,
        mul_min_of_nonneg _ _ hr.le, mul_one, mul_div_cancel₀ _ hr.ne', min_comm]
    rw [harg]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBall_radius_cdf
#print axioms ConvexDistancePolar.unitBall_radius_truncation_smul

namespace ConvexDistancePolar
variable {A : Type*} [MeasurableSpace A]

/-- A product measure restricted by a variable radial cutoff is an actual scale mixture,
provided radial truncation is rescaling with the displayed weight. -/
theorem lintegral_radial_cutoff_scale_mixture
    (σ : Measure A) (ν : Measure ℝ) [SFinite ν]
    (ρ : A → ℝ) (hρ : Measurable ρ) (w : A → ℝ≥0∞) (hw : Measurable w)
    (hscale : ∀ u, ν.restrict (Iic (ρ u)) =
      w u • ν.map (fun t : ℝ => ρ u * t))
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : A × ℝ in {z | z.2 ≤ ρ z.1}, g z.2 ∂(σ.prod ν)) =
      ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂(σ.withDensity w) := by
  let D : Set (A × ℝ) := {z | z.2 ≤ ρ z.1}
  have hD : MeasurableSet D :=
    measurableSet_le measurable_snd (hρ.comp measurable_fst)
  have hp : Measurable (fun z : A × ℝ => g (ρ z.1 * z.2)) :=
    hg.comp ((hρ.comp measurable_fst).mul measurable_snd)
  change (∫⁻ z in D, g z.2 ∂(σ.prod ν)) = _
  have hgD : Measurable (D.indicator (fun z : A × ℝ => g z.2)) :=
    (hg.comp measurable_snd).indicator hD
  rw [← lintegral_indicator hD, lintegral_prod _ hgD.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw hp.lintegral_prod_right']
  apply lintegral_congr
  intro u
  have hi : (fun t : ℝ => D.indicator (fun z => g z.2) (u, t)) =
      (Iic (ρ u)).indicator g := by
    funext t
    by_cases h : t ≤ ρ u <;> simp [D, h]
  have hm : Measurable (fun t : ℝ => ρ u * t) := measurable_const.mul measurable_id
  rw [hi, lintegral_indicator measurableSet_Iic, hscale u, lintegral_smul_measure,
    lintegral_map hg hm, smul_eq_mul]
  rfl

end ConvexDistancePolar

#print axioms ConvexDistancePolar.lintegral_radial_cutoff_scale_mixture

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The maximal radial segment inside a closed star body contained in the unit ball. -/
noncomputable def starRayLength (K : Set E) (u : E) : ℝ :=
  sSup (Icc (0 : ℝ) 1 ∩ {t : ℝ | t • u ∈ K})

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem starRayLength_mem (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K) (u : E) :
    starRayLength K u ∈ Icc (0 : ℝ) 1 ∩ {t : ℝ | t • u ∈ K} := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ∩ {t : ℝ | t • u ∈ K}) :=
    isCompact_Icc.inter_right (hK.preimage (continuous_id.smul continuous_const))
  exact hc.sSup_mem ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa using h0⟩⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem le_starRayLength_iff (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K)
    (hstar : StarConvex ℝ 0 K) (u : E) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a ≤ starRayLength K u ↔ a • u ∈ K := by
  have hm := starRayLength_mem K hK h0 u
  constructor
  · intro h
    by_cases hp : 0 < starRayLength K u
    · have hh := hstar.smul_mem hm.2 (div_nonneg ha hp.le) ((div_le_one hp).2 h)
      rwa [smul_smul, div_mul_cancel₀ _ hp.ne'] at hh
    · have hzero : a = 0 := le_antisymm (h.trans (le_of_not_gt hp)) ha
      simpa [hzero] using h0
  · intro h
    exact le_csSup ⟨1, fun x hx => hx.1.2⟩ ⟨⟨ha, ha1⟩, h⟩

omit [FiniteDimensional ℝ E] in
theorem measurable_starRayLength (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K)
    (hstar : StarConvex ℝ 0 K) : Measurable (starRayLength K) := by
  apply measurable_of_Ici
  intro a
  by_cases ha : a < 0
  · have h : starRayLength K ⁻¹' Ici a = univ :=
      eq_univ_of_forall fun u => ha.le.trans (starRayLength_mem K hK h0 u).1.1
    rw [h]
    exact MeasurableSet.univ
  · by_cases ha1 : a ≤ 1
    · have h : starRayLength K ⁻¹' Ici a = (fun u : E => a • u) ⁻¹' K := by
        ext u
        exact le_starRayLength_iff K hK h0 hstar u a (le_of_not_gt ha) ha1
      rw [h]
      exact (measurable_const.smul measurable_id) hK.measurableSet
    · have h : starRayLength K ⁻¹' Ici a = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun u hu => ha1 (hu.trans (starRayLength_mem K hK h0 u).1.2)
      rw [h]
      exact MeasurableSet.empty

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem starRayLength_cutoff (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K)
    (hstar : StarConvex ℝ 0 K) (hsub : K ⊆ closedBall (0 : E) 1) :
    K = {x : E | ‖x‖ ≤ starRayLength K (rayDirection x)} := by
  have hnorm (x : E) : ‖x‖ • rayDirection x = x := by
    by_cases hx : x = 0
    · simp [hx, rayDirection]
    · rw [rayDirection, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne', one_smul]
  ext x
  constructor
  · intro hx
    apply (le_starRayLength_iff K hK h0 hstar (rayDirection x) ‖x‖ (norm_nonneg x) ?_).2
    · rwa [hnorm]
    · simpa [dist_zero_right] using hsub hx
  · intro hx
    have hx' : ‖x‖ ≤ starRayLength K (rayDirection x) := hx
    have h1 : ‖x‖ ≤ 1 := hx'.trans (starRayLength_mem K hK h0 (rayDirection x)).1.2
    have hh := (le_starRayLength_iff K hK h0 hstar _ _ (norm_nonneg x) h1).1 hx'
    rwa [hnorm] at hh

/-- The radius law of unnormalized restricted ball volume on an actual closed star body
is a weighted mixture of centered ball radii. -/
theorem lintegral_starBody_radius_scale_mixture
    (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E)
    (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K) (hstar : StarConvex ℝ 0 K)
    (hsub : K ⊆ closedBall (0 : E) 1)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    let σ := μ.map rayDirection
    let ν := μ.map (fun x : E => ‖x‖)
    let ρ := starRayLength K
    let w := fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E)
    (∫⁻ x in K, g ‖x‖ ∂μ) =
      ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂(σ.withDensity w) := by
  dsimp only
  let ρ := starRayLength K
  let D : Set (E × ℝ) := {z | z.2 ≤ ρ z.1}
  let f : E → E × ℝ := fun x => (rayDirection x, ‖x‖)
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hD : MeasurableSet D := measurableSet_le measurable_snd (hρ.comp measurable_fst)
  have hf : Measurable f := measurable_rayDirection.prodMk continuous_norm.measurable
  have hpre : f ⁻¹' D = K := (starRayLength_cutoff K hK h0 hstar hsub).symm
  have hj := unitBall_direction_radius_map_prod c μ hμ hzero
  have hj' : μ.map f = (μ.map rayDirection).prod (μ.map (fun x : E => ‖x‖)) := hj
  calc
    (∫⁻ x in K, g ‖x‖ ∂μ) =
        ∫⁻ x, (g ∘ Prod.snd) (f x) ∂(μ.restrict (f ⁻¹' D)) := by rw [hpre]; rfl
    _ = ∫⁻ z, (g ∘ Prod.snd) z ∂((μ.restrict (f ⁻¹' D)).map f) :=
      (lintegral_map (hg.comp measurable_snd) hf).symm
    _ = ∫⁻ z in D, g z.2 ∂((μ.map rayDirection).prod (μ.map (fun x : E => ‖x‖))) := by
      rw [← Measure.restrict_map hf hD, hj']
      rfl
    _ = _ := lintegral_radial_cutoff_scale_mixture _ _ _ hρ _ ((hρ.pow_const _).ennreal_ofReal)
      (fun u => unitBall_radius_truncation_smul c μ hμ hzero hdim _
        (starRayLength_mem K hK h0 u).1.1 (starRayLength_mem K hK h0 u).1.2) g hg

end ConvexDistancePolar

#print axioms ConvexDistancePolar.starRayLength_mem
#print axioms ConvexDistancePolar.le_starRayLength_iff
#print axioms ConvexDistancePolar.measurable_starRayLength
#print axioms ConvexDistancePolar.starRayLength_cutoff
#print axioms ConvexDistancePolar.lintegral_starBody_radius_scale_mixture

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A normalized closed star body yields a probability scale mixture of the actual ball law;
its inverse-power moment is bounded by the reciprocal relative volume. -/
theorem probability_starBody_radius_scale_mixture
    (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E)
    (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K) (hstar : StarConvex ℝ 0 K)
    (hsub : K ⊆ closedBall (0 : E) 1) (hvol : μ K ≠ 0) :
    let σ := μ.map rayDirection
    let ν := μ.map (fun x : E => ‖x‖)
    let ρ := starRayLength K
    let w := fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E)
    let τ := (μ K)⁻¹ • σ.withDensity w
    let α := (μ K)⁻¹ • μ.restrict K
    IsProbabilityMeasure τ ∧ IsProbabilityMeasure α ∧
      (∀ g : ℝ → ℝ≥0∞, Measurable g →
        (∫⁻ x, g ‖x‖ ∂α) = ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂τ) ∧
      (∫⁻ u, (w u)⁻¹ ∂τ) ≤ (μ K)⁻¹ := by
  dsimp only
  let σ := μ.map rayDirection
  let ν := μ.map (fun x : E => ‖x‖)
  let ρ := starRayLength K
  let w := fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E)
  let τ := (μ K)⁻¹ • σ.withDensity w
  let α := (μ K)⁻¹ • μ.restrict K
  change IsProbabilityMeasure τ ∧ IsProbabilityMeasure α ∧
    (∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ x, g ‖x‖ ∂α) = ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂τ) ∧
      (∫⁻ u, (w u)⁻¹ ∂τ) ≤ _
  have hτ (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ x, g ‖x‖ ∂α) = ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂τ := by
    dsimp only [α, τ]
    rw [lintegral_smul_measure, lintegral_smul_measure]
    exact congrArg ((μ K)⁻¹ • ·) (lintegral_starBody_radius_scale_mixture
      c μ hμ hzero hdim K hK h0 hstar hsub g hg)
  have hα : IsProbabilityMeasure α := ⟨by
    simp only [α, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hvol (measure_ne_top μ K)⟩
  let _ : IsProbabilityMeasure α := hα
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map continuous_norm.measurable.aemeasurable
  let _ : IsProbabilityMeasure ν := hν
  have hσ : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map measurable_rayDirection.aemeasurable
  let _ : IsProbabilityMeasure σ := hσ
  have hτprob : IsProbabilityMeasure τ := ⟨by
    have h := hτ (fun _ => 1) measurable_const
    simpa only [lintegral_const, one_mul, measure_univ] using h.symm⟩
  refine ⟨hτprob, hα, hτ, ?_⟩
  have hw : Measurable w := ((measurable_starRayLength K hK h0 hstar).pow_const _).ennreal_ofReal
  have hwi : Measurable (fun u : E => (w u)⁻¹) := hw.inv
  dsimp only [τ]
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ hw hwi]
  calc
    _ ≤ (μ K)⁻¹ * ∫⁻ _ : E, (1 : ℝ≥0∞) ∂σ := by
      exact mul_le_mul_right (lintegral_mono (fun u => ENNReal.mul_inv_le_one (w u))) _
    _ = (μ K)⁻¹ := by simp

end ConvexDistancePolar

#print axioms ConvexDistancePolar.probability_starBody_radius_scale_mixture

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Canonical normalization of ambient volume on the centered closed unit ball. -/
noncomputable def unitBallProb : Measure E :=
  ((volume : Measure E) (closedBall (0 : E) 1))⁻¹ •
    (volume : Measure E).restrict (closedBall (0 : E) 1)

instance unitBallProb_isProbabilityMeasure : IsProbabilityMeasure (unitBallProb : Measure E) := ⟨by
  simp only [unitBallProb, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt (measure_closedBall_pos (μ := (volume : Measure E)) 0 zero_lt_one))
    (measure_closedBall_lt_top.ne)⟩

theorem unitBallProb_zero_singleton (hdim : 0 < Module.finrank ℝ E) :
    (unitBallProb : Measure E) {0} = 0 := by
  have h0 : (volume : Measure E) ({0} : Set E) = 0 := by
    simpa [hdim.ne'] using (Measure.addHaar_closedBall' (volume : Measure E) (0 : E) (r := 0) le_rfl)
  rw [unitBallProb, Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton 0),
    inter_eq_left.mpr (singleton_subset_iff.mpr (mem_closedBall_self zero_le_one)), h0, smul_zero]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBallProb_isProbabilityMeasure
#print axioms ConvexDistancePolar.unitBallProb_zero_singleton

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual normalized star-body radius distribution agrees with the pushforward
of the product of its probability scale law and the independent unit ball radius. -/
theorem starBody_radius_map_eq_scale_product
    (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E)
    (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K) (hstar : StarConvex ℝ 0 K)
    (hsub : K ⊆ closedBall (0 : E) 1) (hvol : μ K ≠ 0) :
    let σ := μ.map rayDirection
    let ν := μ.map (fun x : E => ‖x‖)
    let ρ := starRayLength K
    let w := fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E)
    let τ := (μ K)⁻¹ • σ.withDensity w
    let α := (μ K)⁻¹ • μ.restrict K
    IsProbabilityMeasure τ ∧ IsProbabilityMeasure α ∧
      α.map (fun x : E => ‖x‖) = (τ.prod ν).map (fun z : E × ℝ => ρ z.1 * z.2) ∧
      (∫⁻ u, (w u)⁻¹ ∂τ) ≤ (μ K)⁻¹ ∧
      (∀ᵐ u ∂τ, 0 < ρ u ∧ ρ u ≤ 1) := by
  dsimp only
  let σ := μ.map rayDirection
  let ν := μ.map (fun x : E => ‖x‖)
  let ρ := starRayLength K
  let w := fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E)
  let τ := (μ K)⁻¹ • σ.withDensity w
  let α := (μ K)⁻¹ • μ.restrict K
  change IsProbabilityMeasure τ ∧ IsProbabilityMeasure α ∧
    α.map (fun x : E => ‖x‖) = (τ.prod ν).map (fun z : E × ℝ => ρ z.1 * z.2) ∧
    (∫⁻ u, (w u)⁻¹ ∂τ) ≤ (μ K)⁻¹ ∧ _
  obtain ⟨hτ, hα, hv, hcap⟩ := probability_starBody_radius_scale_mixture
    c μ hμ hzero hdim K hK h0 hstar hsub hvol
  have hνprob : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map continuous_norm.measurable.aemeasurable
  let _ : IsProbabilityMeasure ν := hνprob
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hn : Measurable (fun x : E => ‖x‖) := continuous_norm.measurable
  let f : E × ℝ → ℝ := fun z => ρ z.1 * z.2
  have hf : Measurable f := (hρ.comp measurable_fst).mul measurable_snd
  refine ⟨hτ, hα, ?_, hcap, ?_⟩
  · apply Measure.ext
    intro s hs
    let g : ℝ → ℝ≥0∞ := s.indicator (fun _ => 1)
    have hg : Measurable g := measurable_const.indicator hs
    have key : (∫⁻ a, g a ∂(α.map (fun x : E => ‖x‖))) =
        ∫⁻ a, g a ∂((τ.prod ν).map f) := calc
      _ = ∫⁻ x, g ‖x‖ ∂α := lintegral_map hg hn
      _ = ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂τ := hv g hg
      _ = ∫⁻ z, g (f z) ∂(τ.prod ν) :=
        (lintegral_prod (fun z => g (f z)) (hg.comp hf).aemeasurable).symm
      _ = _ := (lintegral_map hg hf).symm
    simpa only [g, lintegral_indicator_const hs, one_mul] using key
  · have hw : Measurable w := (hρ.pow_const _).ennreal_ofReal
    have hfin : (∫⁻ u, (w u)⁻¹ ∂τ) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt hcap (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hvol)))
    filter_upwards [ae_lt_top hw.inv hfin] with u hu
    have hr := (starRayLength_mem K hK h0 u).1
    have hpos : 0 < ρ u := by
      by_contra! hz
      have hr0 : ρ u = 0 := le_antisymm hz hr.1
      simp [w, hr0, hdim.ne'] at hu
    exact ⟨hpos, hr.2⟩

end ConvexDistancePolar

#print axioms ConvexDistancePolar.starBody_radius_map_eq_scale_product

namespace ConvexDistancePolar
variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E] [NormedAddCommGroup E]

/-- The exact factorization of the second moment for a ball-radius scale mixture. -/
theorem radial_product_second_moment
    (α : Measure E) (τ : Measure A) (ν : Measure ℝ) [SFinite τ] [SFinite ν]
    (ρ : A → ℝ) (hρ : Measurable ρ) (hn : Measurable (fun x : E => ‖x‖))
    (h : α.map (fun x : E => ‖x‖) = (τ.prod ν).map (fun z : A × ℝ => ρ z.1 * z.2)) :
    (∫ x, ‖x‖ ^ 2 ∂α) = (∫ u, ρ u ^ 2 ∂τ) * ∫ t, t ^ 2 ∂ν := by
  let f : A × ℝ → ℝ := fun z => ρ z.1 * z.2
  let g : ℝ → ℝ := fun t => t ^ 2
  have hg : Measurable g := measurable_id.pow_const _
  have hf : Measurable f := (hρ.comp measurable_fst).mul measurable_snd
  calc
    _ = ∫ t, g t ∂(α.map (fun x : E => ‖x‖)) :=
      (integral_map hn.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ t, g t ∂((τ.prod ν).map f) := by rw [h]
    _ = ∫ z, g (f z) ∂(τ.prod ν) :=
      integral_map hf.aemeasurable hg.aestronglyMeasurable
    _ = _ := by simpa only [f, g, mul_pow] using
      (integral_prod_mul (μ := τ) (ν := ν) (L := ℝ) (fun u => ρ u ^ 2) (fun t => t ^ 2))

end ConvexDistancePolar

#print axioms ConvexDistancePolar.radial_product_second_moment


namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The normalized measure of a smaller concentric ball has the law of the
unit radius multiplied by its outer radius. -/
theorem normalized_subball_radius_map
    (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    let β := (μ (closedBall (0 : E) r))⁻¹ • μ.restrict (closedBall (0 : E) r)
    let ν := μ.map (fun x : E => ‖x‖)
    IsProbabilityMeasure β ∧ β.map (fun x : E => ‖x‖) = ν.map (fun t : ℝ => r * t) := by
  dsimp only
  let ν := μ.map (fun x : E => ‖x‖)
  let w := ENNReal.ofReal (r ^ Module.finrank ℝ E)
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  have hwt : w ≠ ∞ := ENNReal.ofReal_ne_top
  have hz := cap_unitBall_direction_radius_le c (univ : Set E) MeasurableSet.univ r hr hr1
  rw [← hμ] at hz
  have hv : μ (closedBall (0 : E) r) = w := by
    simpa only [preimage_univ, univ_inter, measure_univ, mul_one, w] using hz
  have hn : Measurable (fun x : E => ‖x‖) := continuous_norm.measurable
  have hs : (fun x : E => ‖x‖) ⁻¹' Iic r = closedBall (0 : E) r := by
    ext x
    simp [dist_zero_right]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hv]
    exact ENNReal.inv_mul_cancel hw0 hwt
  · rw [Measure.map_smul, ← hs, ← Measure.restrict_map hn measurableSet_Iic, hs, hv,
      unitBall_radius_truncation_smul c μ hμ hzero hdim r hr.le hr1,
      smul_smul]
    simp [w, ENNReal.inv_mul_cancel hw0 hwt]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.normalized_subball_radius_map

namespace ConvexDistancePolar
variable {A : Type*} [MeasurableSpace A]

/-- Convert the extended inverse power from the geometric mixture to the real
inverse power of squared scale needed for the moment Jensen estimate. -/
theorem real_inverse_squared_scale_cap (τ : Measure A) (ρ : A → ℝ) (hρ : Measurable ρ)
    (hpos : ∀ᵐ u ∂τ, 0 < ρ u) (d : ℕ) (v : ℝ≥0∞) (hv : v ≠ 0)
    (hcap : (∫⁻ u, (ENNReal.ofReal (ρ u ^ d))⁻¹ ∂τ) ≤ v⁻¹) :
    Integrable (fun u => (ρ u ^ 2) ^ (-(d : ℝ) / 2)) τ ∧
      (∫ u, (ρ u ^ 2) ^ (-(d : ℝ) / 2) ∂τ) ≤ v.toReal⁻¹ := by
  let f := fun u => (ρ u ^ 2) ^ (-(d : ℝ) / 2)
  have hfm : Measurable f := (hρ.pow_const (2 : ℕ)).pow_const _
  have hfn : 0 ≤ᵐ[τ] f := Filter.Eventually.of_forall fun u => Real.rpow_nonneg (sq_nonneg _) _
  have heq : (fun u => ENNReal.ofReal (f u)) =ᵐ[τ]
      (fun u => (ENNReal.ofReal (ρ u ^ d))⁻¹) := by
    filter_upwards [hpos] with u hu
    have hexp : 2 * (-(d : ℝ) / 2) = -(d : ℝ) := by ring
    dsimp only [f]
    rw [← Real.rpow_natCast_mul hu.le 2, Nat.cast_ofNat, hexp,
      Real.rpow_neg hu.le, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hu _)]
  have hli : (∫⁻ u, ENNReal.ofReal (f u) ∂τ) ≤ v⁻¹ := (lintegral_congr_ae heq).trans_le hcap
  have hfin : v⁻¹ < ∞ := ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hv)
  constructor
  · exact ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hfn).2 (hli.trans_lt hfin)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hfn hfm.aestronglyMeasurable,
      ← ENNReal.toReal_inv]
    exact ENNReal.toReal_mono hfin.ne hli

end ConvexDistancePolar

#print axioms ConvexDistancePolar.real_inverse_squared_scale_cap

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The geometric radius mixture in squared-scale form, against an independent full
point of the actual unit ball, with positive mean scale and the real inverse-moment cap. -/
theorem starBody_exists_squared_scale (K : Set E) (hK : IsClosed K)
    (h0 : 0 ∈ K) (hstar : StarConvex ℝ 0 K) (hsub : K ⊆ closedBall (0 : E) 1)
    (hdim : 0 < Module.finrank ℝ E) (hvol : (unitBallProb : Measure E) K ≠ 0) :
    let η := (unitBallProb : Measure E)
    let v := η K
    let α := v⁻¹ • η.restrict K
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsProbabilityMeasure α ∧
      α.map (fun x : E => ‖x‖) =
        (ν.prod η).map (fun z : ℝ × E => Real.sqrt z.1 * ‖z.2‖) ∧
      (∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1) ∧
      Integrable (fun s : ℝ => s) ν ∧
      0 < (∫ s, s ∂ν) ∧ (∫ s, s ∂ν) ≤ 1 ∧
      Integrable (fun s : ℝ => s ^ (-(Module.finrank ℝ E : ℝ) / 2)) ν ∧
      (∫ s, s ^ (-(Module.finrank ℝ E : ℝ) / 2) ∂ν) ≤ v.toReal⁻¹ := by
  dsimp only
  let η := (unitBallProb : Measure E)
  let c := ((volume : Measure E) (closedBall (0 : E) 1))⁻¹
  let ρ := starRayLength K
  let τ := (η K)⁻¹ • (η.map rayDirection).withDensity
    (fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E))
  let α := (η K)⁻¹ • η.restrict K
  let S : E → ℝ := fun u => ρ u ^ 2
  let ν := τ.map S
  let P : ℝ × E → ℝ := fun z => Real.sqrt z.1 * ‖z.2‖
  let J : E × ℝ → ℝ := fun z => ρ z.1 * z.2
  let f : ℝ → ℝ := fun s => s ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hη : η = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1) := by
    simp only [η, c, unitBallProb, Measure.restrict_smul]
  obtain ⟨hτ, hα, hj, hcap, hbound⟩ := starBody_radius_map_eq_scale_product c η
    hη (unitBallProb_zero_singleton hdim) hdim K hK h0 hstar hsub hvol
  have ht : IsProbabilityMeasure τ := hτ
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hn : Measurable (fun x : E => ‖x‖) := continuous_norm.measurable
  have hS : Measurable S := hρ.pow_const _
  have hP : Measurable P := (Real.continuous_sqrt.measurable.comp measurable_fst).mul
    (hn.comp measurable_snd)
  have hJ : Measurable J := (hρ.comp measurable_fst).mul measurable_snd
  let _ : IsProbabilityMeasure τ := ht
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hS.aemeasurable
  have hprod1 : ν.prod η = (τ.prod η).map (Prod.map S id) := by
    simpa only [Measure.map_id] using (Measure.map_prod_map τ η hS measurable_id)
  have hprod2 : τ.prod (η.map (fun x : E => ‖x‖)) =
      (τ.prod η).map (Prod.map id (fun x : E => ‖x‖)) := by
    simpa only [Measure.map_id] using (Measure.map_prod_map τ η measurable_id hn)
  have hEq : J ∘ Prod.map id (fun x : E => ‖x‖) = P ∘ Prod.map S id := by
    funext z
    change ρ z.1 * ‖z.2‖ = Real.sqrt (ρ z.1 ^ 2) * ‖z.2‖
    rw [Real.sqrt_sq (starRayLength_mem K hK h0 z.1).1.1]
  have hfinal : α.map (fun x : E => ‖x‖) = (ν.prod η).map P := calc
    _ = (τ.prod (η.map (fun x : E => ‖x‖))).map J := hj
    _ = (τ.prod η).map (J ∘ Prod.map id (fun x : E => ‖x‖)) := by
      rw [hprod2, Measure.map_map hJ (measurable_id.prodMap hn)]
    _ = (ν.prod η).map P := by
      rw [hEq, hprod1, Measure.map_map hP (hS.prodMap measurable_id)]
  have hνB : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1 := by
    apply (ae_map_iff (μ := τ) hS.aemeasurable
      (p := fun s : ℝ => s ∈ Ioc (0 : ℝ) 1) measurableSet_Ioc).2
    exact hbound.mono fun u hu => ⟨pow_pos hu.1 _, pow_le_one₀ hu.1.le hu.2⟩
  have hνi : Integrable (fun s : ℝ => s) ν := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable 1
    exact hνB.mono fun s hs => by simpa [Real.norm_eq_abs, abs_of_pos hs.1] using hs.2
  have hνp : 0 < ∫ s, s ∂ν := by
    let _ : IsProbabilityMeasure ν := hν
    apply (integral_pos_iff_support_of_nonneg_ae (hνB.mono fun s hs => hs.1.le) hνi).2
    have hs : Function.support (fun s : ℝ => s) =ᵐ[ν] univ := by
      filter_upwards [hνB] with s hs
      apply propext
      change s ≠ 0 ↔ True
      exact iff_true_intro hs.1.ne'
    rw [measure_congr hs, measure_univ]
    exact zero_lt_one
  have hνm : (∫ s, s ∂ν) ≤ 1 := by
    let _ : IsProbabilityMeasure ν := hν
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hνi (integrable_const 1) (hνB.mono fun s hs => hs.2)
  obtain ⟨hfi, hfI⟩ := real_inverse_squared_scale_cap τ ρ hρ
    (hbound.mono fun u hu => hu.1) (Module.finrank ℝ E) (η K) hvol hcap
  have hf : Measurable f := measurable_id.pow_const _
  have hfiν : Integrable f ν :=
    (integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable).2 hfi
  have hfIν : (∫ s, f s ∂ν) ≤ (η K).toReal⁻¹ := by
    rw [show ν = τ.map S from rfl, integral_map hS.aemeasurable hf.aestronglyMeasurable]
    exact hfI
  exact ⟨ν, hν, hα, hfinal, hνB, hνi, hνp, hνm, hfiν, hfIν⟩

end ConvexDistancePolar

#print axioms ConvexDistancePolar.starBody_exists_squared_scale
