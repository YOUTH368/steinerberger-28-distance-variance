/- SPDX-License-Identifier: MIT -/
import SymmetricProjectedInner
import SymmetricAngularUpper
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def projectedPositiveRadialSet (C:Set E) (e:E) (he:‖e‖=1) (h τ:ℝ) : Set (ℝ∙e)ᗮ :=
  { y | ∃ f:E, ‖f‖=1 ∧ 0≤⟪f,e⟫_ℝ ∧
    (∃ r:ℝ,1+τ*h≤r ∧ r•f∈C) ∧
    y=(Real.sqrt h)⁻¹ • (canonicalAxisCoordinates e he f).2 }

private theorem rescale_disk {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b:ℝ} (ha:0≤a) (hb:0<b) {y:F} (hy:‖y‖≤b) :
    ∃ x:F, ‖x‖≤a ∧ dist y x≤|b-a| := by
  let x := (a/b)•y
  have hab : 0≤a/b := div_nonneg ha hb.le
  refine ⟨x,?_,?_⟩
  · unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hab]
    calc
      _≤(a/b)*b := mul_le_mul_of_nonneg_left hy hab
      _=a := by field_simp
  · rw [dist_eq_norm]
    have heq : y-x=(1-a/b)•y := by unfold x; rw [sub_smul,one_smul]
    rw [heq,norm_smul,Real.norm_eq_abs]
    calc
      _≤|1-a/b| * b := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
      _=|b-a| := by
        rw [show 1-a/b=(b-a)/b by field_simp,abs_div,abs_of_pos hb]
        field_simp

/-- Genuine projectively oriented angular radial superlevels converge in
Hausdorff distance to the full calibrated transverse disk. -/
theorem symmetric_projected_radial_superlevel_disk_hausdorff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ) (hτ1:τ<1) :
    Tendsto (fun i => hausdorffDist
      (projectedPositiveRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ)
      (closedBall 0 (calibratedRadialLevelRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) τ))) l (𝓝 0) := by
  let H := fun i=>unitHausdorff (K i)
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  let a := calibratedRadialLevelRadius T
  have hd0 : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have ha : 0<a τ := (calibrated_radial_level_radius_spec hT hτ hτ1).1
  have hcont : Continuous a := by unfold a calibratedRadialLevelRadius; fun_prop
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hδprop⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε/4) (by positivity : 0<ε/4)
  let η := min (δ/4) (min (τ/2) ((1-τ)/4))
  have hη : 0<η := by unfold η; positivity
  have hηδ : η≤δ/4 := min_le_left _ _
  have hητ : η≤τ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η≤(1-τ)/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hτlo : 0<τ-η := by linarith
  have hτhi : τ+2*η<1 := by linarith
  have hamin : |a (τ-η)-a τ|<ε/4 := by
    have hd' : dist (τ-η) τ<δ := by rw [Real.dist_eq,show τ-η-τ= -η by ring,abs_neg,abs_of_pos hη]; linarith
    simpa only [Real.dist_eq] using hδprop hd'
  have haplus : |a (τ+2*η)-a τ|<ε/4 := by
    have hd' : dist (τ+2*η) τ<δ := by rw [Real.dist_eq,show τ+2*η-τ=2*η by ring,abs_of_nonneg (by positivity)]; linarith
    simpa only [Real.dist_eq] using hδprop hd'
  have haminpos : 0<a (τ-η) := (calibrated_radial_level_radius_spec hT hτlo (by linarith)).1
  have hapluspos : 0<a (τ+2*η) := (calibrated_radial_level_radius_spec hT (by positivity) hτhi).1
  have hU := symmetric_radial_level_projective_angular_upper e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex hτ hη hτlo (by linarith) (show 0<ε/4 by positivity)
  have hL := symmetric_radial_level_projected_inner_approximation e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex hτ hη hτhi
  have hSmall := hH.eventually (Iio_mem_nhds (show 0<ε/8 by positivity))
  filter_upwards [hU,hL,hSmall,hPos] with i hu hl hs hp
  let C := closure (K i)
  let F := canonicalAxisCoordinates (e i) (he i)
  let S := projectedPositiveRadialSet C (e i) (he i) (H i) τ
  let B := closedBall (0:(ℝ∙e i)ᗮ) (a τ)
  have hbd : hausdorffDist S B≤ε/2 := by
    apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
    · rintro y ⟨f,hf,hdot,⟨r,hr,hrmem⟩,rfl⟩
      have hChord : ‖e i-f‖≤‖-e i-f‖ := by
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [norm_sub_sq_real,norm_sub_sq_real,norm_neg,inner_neg_left]
        have hcomm := real_inner_comm (e i) f
        linarith
      have hU' := hu f hf r hr hrmem
      rw [min_eq_left hChord] at hU'
      obtain ⟨_,hFe,hN⟩ := canonicalAxisCoordinates_data (e i) (he i)
      have htrans : ‖(F f).2‖≤‖e i-f‖ := by
        have hn := hN (e i-f)
        change (F (e i-f)).1^2+‖(F (e i-f)).2‖^2=‖e i-f‖^2 at hn
        change F (e i)=(1,0) at hFe
        rw [map_sub,hFe] at hn
        change (1-(F f).1)^2+‖0-(F f).2‖^2=‖e i-f‖^2 at hn
        rw [zero_sub,norm_neg] at hn
        nlinarith [norm_nonneg (F f).2,norm_nonneg (e i-f),sq_nonneg (1-(F f).1)]
      let y := (Real.sqrt (H i))⁻¹ • (F f).2
      have hy : ‖y‖≤a (τ-η)+ε/4 := by
        unfold y
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),←div_eq_inv_mul]
        exact (div_le_div_of_nonneg_right htrans (Real.sqrt_nonneg _)).trans hU'.le
      obtain ⟨x,hx,hdx⟩ := rescale_disk ha.le (show 0<a (τ-η)+ε/4 by positivity) hy
      refine ⟨x,?_,hdx.trans ?_⟩
      · simpa [B,mem_closedBall,dist_zero_right] using hx
      · rw [show a (τ-η)+ε/4-a τ=(a (τ-η)-a τ)+ε/4 by ring]
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity : 0≤ε/4)]; linarith)
    · intro z hz
      have hz' : ‖z‖≤a τ := by simpa [B,mem_closedBall,dist_zero_right] using hz
      obtain ⟨x,hx,hdx⟩ := rescale_disk hapluspos.le ha hz'
      obtain ⟨f,hf,r,hr,hrmem,hdot,herr⟩ := hl x hx
      let y := (Real.sqrt (H i))⁻¹ • (F f).2
      refine ⟨y,⟨f,hf,hdot,⟨r,hr,hrmem⟩,rfl⟩,?_⟩
      have hdy : dist x y≤2*H i := by rw [dist_comm,dist_eq_norm]; exact herr
      have hdx' : dist z x<ε/4 := by rw [abs_sub_comm] at hdx; exact hdx.trans_lt haplus
      exact (dist_triangle z x y).trans (by linarith [hdx',hdy])
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  exact hbd.trans_lt (by linarith)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_projected_radial_superlevel_disk_hausdorff
