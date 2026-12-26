import PlanarNativeSlice08

set_option warningAsError true
namespace NativeLow
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
open MeasureTheory Set
open Filter ProbabilityTheory
open scoped Topology
open MeasureTheory Set Metric
open scoped ENNReal
open scoped Laplacian Topology ENNReal
open MeasureTheory Set Metric Filter
open scoped ENNReal Laplacian Topology
open MeasureTheory ComplexConjugate Finset
open MeasureTheory Set Metric ProbabilityTheory
open MeasureTheory Set
open scoped ENNReal Polynomial
namespace DiskMeanProof

theorem integral_sqrt_eq_of_pow_moments {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : Y → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (hfb : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) 4) (hgb : ∀ᵐ y ∂ν, g y ∈ Icc (0:ℝ) 4)
    (hm : ∀ n : ℕ, (∫ x, f x ^ n ∂μ) = ∫ y, g y ^ n ∂ν) :
    (∫ x, Real.sqrt (f x) ∂μ) = ∫ y, Real.sqrt (g y) ∂ν := by
  have aux {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
      {h : Z → ℝ} (hh : AEMeasurable h ρ) (hb : ∀ᵐ z ∂ρ, h z ∈ Icc (0:ℝ) 4) :
      ∀ n : ℕ, Integrable (fun z => h z ^ n) ρ := by
    intro n
    apply (integrable_const (4^n : ℝ)).mono' (hh.pow_const n).aestronglyMeasurable
    filter_upwards [hb] with z hz
    rw [Real.norm_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_pow_left₀ hz.1 hz.2 _
  have saux {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
      {h : Z → ℝ} (hh : AEMeasurable h ρ) (hb : ∀ᵐ z ∂ρ, h z ∈ Icc (0:ℝ) 4) :
      Integrable (fun z => Real.sqrt (h z)) ρ := by
    apply (integrable_const (Real.sqrt 4)).mono'
      (Real.continuous_sqrt.measurable.comp_aemeasurable hh).aestronglyMeasurable
    filter_upwards [hb] with z hz
    change ‖Real.sqrt (h z)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hz.2
  have hpoly (p : ℝ[X]) :
      (∫ x, p.eval (f x) ∂μ) = ∫ y, p.eval (g y) ∂ν := by
    simp only [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum (f := fun i x => p.coeff i * f x ^ i) _
      (fun i _ => (aux hf hfb i).const_mul _),
      integral_finsetSum (f := fun i y => p.coeff i * g y ^ i) _
      (fun i _ => (aux hg hgb i).const_mul _)]
    simp_rw [integral_const_mul, hm]
  have pai {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
      {h : Z → ℝ} (hh : AEMeasurable h ρ) (hb : ∀ᵐ z ∂ρ, h z ∈ Icc (0:ℝ) 4)
      (p : ℝ[X]) : Integrable (fun z => p.eval (h z)) ρ := by
    simp only [Polynomial.eval_eq_sum_range]
    exact integrable_finsetSum _ (fun i _ => (aux hh hb i).const_mul _)
  have bound {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
      {h : Z → ℝ} (hh : AEMeasurable h ρ) (hb : ∀ᵐ z ∂ρ, h z ∈ Icc (0:ℝ) 4)
      (p : ℝ[X]) {δ : ℝ}
      (hp : ∀ t ∈ Icc (0:ℝ) 4, |p.eval t - Real.sqrt t| < δ) :
      |(∫ z, p.eval (h z) ∂ρ) - (∫ z, Real.sqrt (h z) ∂ρ)| ≤ δ := by
    rw [← integral_sub (pai hh hb p) (saux hh hb), ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ z, ‖p.eval (h z) - Real.sqrt (h z)‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Z, δ ∂ρ := by
        apply integral_mono_ae ((pai hh hb p).sub (saux hh hb)).norm (integrable_const _)
        filter_upwards [hb] with z hz
        exact (hp _ hz).le
      _ = δ := by simp
  by_contra H
  let ε := |(∫ x, Real.sqrt (f x) ∂μ) - (∫ y, Real.sqrt (g y) ∂ν)| / 2
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr H)) (by norm_num)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 4 Real.sqrt
    Real.continuous_sqrt.continuousOn (ε/2) (by positivity)
  have hx := abs_le.mp (bound hf hfb p hp)
  have hy := abs_le.mp (bound hg hgb p hp)
  rw [← hpoly p] at hy
  have ha : |(∫ x, Real.sqrt (f x) ∂μ) - (∫ y, Real.sqrt (g y) ∂ν)| ≤ ε :=
    abs_le.mpr ⟨by linarith [hx.2,hy.1], by linarith [hx.1,hy.2]⟩
  dsimp [ε] at ha hε
  linarith

end DiskMeanProof
open MeasureTheory Set Finset
open scoped ENNReal
namespace DiskMeanProof

theorem choose_central_step (n : ℕ) :
    (((2*(n+1)).choose (n+1) : ℕ) : ℝ) * ((n:ℝ)+1) =
      2 * (((2*n).choose n : ℕ) : ℝ) * (2*(n:ℝ)+1) := by
  have a := Nat.choose_mul_succ_eq (2*n) n
  rw [show 2*n+1-n=n+1 by omega] at a
  have b := Nat.add_one_mul_choose_eq (2*n+1) n
  rw [show 2*n+1+1=2*(n+1) by omega] at b
  have A : ((2*n).choose n : ℝ) * ((2*(n:ℝ))+1) =
      ((2*n+1).choose n : ℝ) * ((n:ℝ)+1) := by exact_mod_cast a
  have B : (2*((n:ℝ)+1)) * ((2*n+1).choose n : ℝ) =
      ((2*(n+1)).choose (n+1) : ℝ) * ((n:ℝ)+1) := by exact_mod_cast b
  nlinarith only [A,B]

theorem sin_even_integral (n : ℕ) :
    (∫ x : ℝ in 0..Real.pi, Real.sin x ^ (2*n)) =
     Real.pi * ((2*n).choose n : ℝ) / 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega, integral_sin_pow, ih]
    simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero _), zero_mul,
      sub_self, zero_div, zero_add, Nat.cast_mul, Nat.cast_ofNat,
      pow_succ]
    have H := choose_central_step n
    rw [show 2*(n+1) = 2*n+2 by omega] at H
    have hn : ((n:ℝ)+1) ≠ 0 := by positivity
    have hn' : (2*(n:ℝ)+2) ≠ 0 := by positivity
    have hp : (4:ℝ)^n ≠ 0 := by positivity
    have hRatio : ((2*n+2).choose (n+1) : ℝ) =
        2 * ((2*n).choose n : ℝ) * (2*(n:ℝ)+1) / ((n:ℝ)+1) :=
      (eq_div_iff hn).2 H
    rw [hRatio]
    field_simp
    ring

theorem choose_weight_div (n j : ℕ) (hj : j ≤ n) :
    (n.choose j : ℝ) / ((j:ℝ)+1) = ((n+1).choose (n-j) : ℝ) / ((n:ℝ)+1) := by
  have a := Nat.add_one_mul_choose_eq n j
  rw [← Nat.choose_symm (show j+1 ≤ n+1 by omega),
    show n+1-(j+1) = n-j by omega] at a
  have aa : ((n:ℝ)+1) * (n.choose j : ℝ) =
      ((n+1).choose (n-j) : ℝ) * ((j:ℝ)+1) := by exact_mod_cast a
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  linarith only [aa]

theorem disk_choose_sum (n : ℕ) :
    (∑ j ∈ range (n+1), (n.choose j : ℝ)^2 / (((j:ℝ)+1) * (((n-j:ℕ):ℝ)+1))) =
     ((2*n+2).choose n : ℝ) / ((n:ℝ)+1)^2 := by
  have hV := Nat.add_choose_eq (n+1) (n+1) n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show n+1+(n+1)=2*n+2 by omega] at hV
  have hV' : ((2*n+2).choose n : ℝ) =
      ∑ j ∈ range (n+1), ((n+1).choose j : ℝ) * ((n+1).choose (n-j) : ℝ) := by
    exact_mod_cast hV
  rw [hV', Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' := Finset.mem_range_succ_iff.mp hj
  have hsym := Nat.choose_symm hj'
  calc
    _ = ((n.choose j : ℝ) / ((j:ℝ)+1)) *
          ((n.choose (n-j) : ℝ) / (((n-j:ℕ):ℝ)+1)) := by rw [hsym, div_mul_div_comm, sq]
    _ = _ := by
      rw [choose_weight_div n j hj', choose_weight_div n (n-j) (Nat.sub_le _ _),
        show n-(n-j)=j by omega, div_mul_div_comm, ← sq, mul_comm ((n+1).choose (n-j) : ℝ)]

end DiskMeanProof

open MeasureTheory Set
open scoped ENNReal
namespace DiskMeanProof

def radialWeight (u : ℝ) : ℝ := 4*u*(1-u^2)
noncomputable def angleWeight (t : ℝ) : ℝ := (2 / Real.pi) * Real.sin t^2
noncomputable def radialLaw : Measure ℝ :=
    ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity (fun u => ENNReal.ofReal (radialWeight u))
noncomputable def angleLaw : Measure ℝ :=
    ((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).withDensity (fun t => ENNReal.ofReal (angleWeight t))

theorem radialLaw_pow (k : ℕ) :
    (∫ u : ℝ, u^k ∂radialLaw) = 8 / ((k+2:ℝ) * (k+4:ℝ)) := by
  unfold radialLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold radialWeight; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  calc
    _ = ∫ u : ℝ in Ioc 0 1, 4*(u^(k+1)-u^(k+3)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hout : 0 ≤ radialWeight u := by
        unfold radialWeight
        exact mul_nonneg (by linarith [hu.1]) (sub_nonneg.mpr
          (by simpa only [one_pow] using pow_le_pow_left₀ hu.1.le hu.2 2))
      change (ENNReal.ofReal (radialWeight u)).toReal • u^k = 4*(u^(k+1)-u^(k+3))
      rw [ENNReal.toReal_ofReal hout, smul_eq_mul, radialWeight,
        show k+3 = (k+1)+2 by omega, pow_add u k 1, pow_add u (k+1) 2, pow_add u k 1]
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop), integral_pow, integral_pow]
      simp only [one_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      rw [zero_pow (show k+1+1 ≠ 0 by omega), zero_pow (show k+3+1 ≠ 0 by omega)]
      have hv : 0 < (k:ℝ)+2 := by positivity
      have hw : 0 < (k:ℝ)+4 := by positivity
      field_simp
      ring

theorem angleLaw_sin_pow (k : ℕ) :
    (∫ t : ℝ, Real.sin t^k ∂angleLaw) =
      (2 / Real.pi) * (∫ t : ℝ in 0..Real.pi, Real.sin t^(k+2)) := by
  unfold angleLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold angleWeight; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _,
    intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  change (ENNReal.ofReal (angleWeight x)).toReal • Real.sin x^k =
    (2/Real.pi)*Real.sin x^(k+2)
  rw [ENNReal.toReal_ofReal (show 0 ≤ angleWeight x from by unfold angleWeight; positivity),
    angleWeight, smul_eq_mul, pow_add]
  ring

theorem withDensity_finite_of_ae_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ≥0∞} {B : ℝ≥0∞}
    (hB : B ≠ ∞) (h : ∀ᵐ x ∂μ, f x ≤ B) :
    IsFiniteMeasure (μ.withDensity f) := by
  apply isFiniteMeasure_withDensity
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae h) (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hB.lt_top (measure_lt_top _ _)))

theorem radialLaw_prob : IsProbabilityMeasure radialLaw := by
  have hb : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc 0 1),
      ENNReal.ofReal (radialWeight u) ≤ ENNReal.ofReal 4 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply ENNReal.ofReal_le_ofReal
    unfold radialWeight
    have hx : 1-u^2 ≤ (1:ℝ) := sub_le_self _ (sq_nonneg _)
    calc
      _ ≤ (4*u)*1 := mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) hu.1.le)
      _ ≤ 4 := by linarith [hu.2]
  let _ : IsFiniteMeasure radialLaw := withDensity_finite_of_ae_bound ENNReal.ofReal_ne_top hb
  have hm := radialLaw_pow 0
  simp only [pow_zero, Nat.cast_zero, zero_add, integral_const, smul_eq_mul, mul_one] at hm
  norm_num at hm
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp hm

theorem angleLaw_prob : IsProbabilityMeasure angleLaw := by
  have hb : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioc 0 Real.pi),
      ENNReal.ofReal (angleWeight u) ≤ ENNReal.ofReal (2/Real.pi) :=
    Filter.Eventually.of_forall fun u => ENNReal.ofReal_le_ofReal
      (by unfold angleWeight; exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _))
  let _ : IsFiniteMeasure angleLaw := withDensity_finite_of_ae_bound ENNReal.ofReal_ne_top hb
  have hm := angleLaw_sin_pow 0
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, zero_add, integral_sin_sq,
    Real.sin_zero, Real.sin_pi, zero_mul, sub_zero] at hm
  have h1 : angleLaw.real univ = 1 := hm.trans (by field_simp [Real.pi_ne_zero])
  constructor
  exact (ENNReal.toReal_eq_one_iff _).mp h1

noncomputable def modelDist (p : ℝ × ℝ) : ℝ := 2*p.1*Real.sin p.2

theorem modelDist_pow (k : ℕ) :
    (∫ p, modelDist p ^ k ∂radialLaw.prod angleLaw) =
    2^k * (8 / ((k+2:ℝ)*(k+4:ℝ))) *
      ((2/Real.pi) * (∫ t : ℝ in 0..Real.pi, Real.sin t^(k+2))) := by
  let _ := radialLaw_prob
  let _ := angleLaw_prob
  simp only [modelDist, mul_pow, ← mul_assoc]
  simp_rw [mul_assoc ((2:ℝ)^k)]
  rw [integral_const_mul, integral_prod_mul (fun u : ℝ => u^k)
    (fun t : ℝ => Real.sin t^k), radialLaw_pow, angleLaw_sin_pow]
  ring

theorem modelDist_nonneg_le_two : ∀ᵐ p ∂radialLaw.prod angleLaw, modelDist p ∈ Icc (0:ℝ) 2 := by
  let _ := radialLaw_prob
  let _ := angleLaw_prob
  have hu : ∀ᵐ u ∂radialLaw, u ∈ Ioc (0:ℝ) 1 := by
    unfold radialLaw
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_mem measurableSet_Ioc
  have ht : ∀ᵐ t ∂angleLaw, t ∈ Ioc (0:ℝ) Real.pi := by
    unfold angleLaw
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_mem measurableSet_Ioc
  apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet {p : ℝ × ℝ | modelDist p ∈ Icc (0:ℝ) 2} by
    exact (show Measurable modelDist by unfold modelDist; fun_prop) measurableSet_Icc)).2
  filter_upwards [hu] with u hu
  filter_upwards [ht] with t ht
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2
  exact ⟨mul_nonneg (by linarith [hu.1]) hsin,
    (mul_le_of_le_one_right (by linarith [hu.1]) (Real.sin_le_one t)).trans (by linarith [hu.2])⟩

end DiskMeanProof

open MeasureTheory Set Metric Finset
open scoped ENNReal
namespace DiskMeanProof

theorem unitDisk_to_normalized :
    PlanarDiskMoments.uniformDisk =
      ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1) := by
  unfold PlanarDiskMoments.uniformDisk PlanarDiskMoments.diskV PlanarDiskMoments.disk
  rw [Measure.restrict_smul, VarianceCut.closedDisk_restrict_eq_open]

theorem disk_moment_simplified (n : ℕ) :
    (∫ z : ℂ × ℂ, ‖z.1-z.2‖^(2*n)
      ∂PlanarDiskMoments.uniformDisk.prod PlanarDiskMoments.uniformDisk) =
      ((2*n+2).choose n : ℝ) / ((n:ℝ)+1)^2 := by
  rw [PlanarDiskMoments.pair_disk_moment, Finset.mul_sum, ← disk_choose_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h₁ : (j:ℝ)+1 ≠ 0 := by positivity
  have h₂ : ((↑(n-j) : ℝ)+1) ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero]

theorem model_moment_simplified (n : ℕ) :
    (∫ p, modelDist p ^ (2*n) ∂radialLaw.prod angleLaw) =
      ((2*n+2).choose n : ℝ) / ((n:ℝ)+1)^2 := by
  rw [modelDist_pow, show 2*n+2=2*(n+1) by omega, sin_even_integral, pow_mul]
  norm_num only [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  have h := Nat.choose_succ_right_eq (2*n+2) n
  rw [show 2*n+2-n=n+2 by omega] at h
  have h' : ((2*n+2).choose (n+1) : ℝ) * ((n:ℝ)+1) =
      ((2*n+2).choose n : ℝ) * ((n:ℝ)+2) := by exact_mod_cast h
  rw [show 2*(n+1)=2*n+2 by omega]
  have nz1 : (n:ℝ)+1 ≠ 0 := by positivity
  have nz2 : (n:ℝ)+2 ≠ 0 := by positivity
  have hp4 : (4:ℝ)^n ≠ 0 := by positivity
  have ha : 2*(n:ℝ)+2 = 2*((n:ℝ)+1) := by ring
  have hb : 2*(n:ℝ)+4 = 2*((n:ℝ)+2) := by ring
  rw [ha,hb]
  have hRatio : ((2*n+2).choose (n+1) : ℝ) =
      ((2*n+2).choose n : ℝ) * ((n:ℝ)+2) / ((n:ℝ)+1) :=
    (eq_div_iff nz1).2 h'
  rw [hRatio]
  field_simp [Real.pi_ne_zero]
  all_goals ring

theorem unitDisk_adist_le_two : ∀ᵐ z ∂PlanarDiskMoments.uniformDisk.prod
    PlanarDiskMoments.uniformDisk, ‖z.1-z.2‖ ≤ 2 := by
  let _ : IsProbabilityMeasure PlanarDiskMoments.uniformDisk := by
    rw [unitDisk_to_normalized]
    exact VarianceCut.planar_normalized_disk_probability
  have hm : ∀ᵐ z ∂PlanarDiskMoments.uniformDisk, z ∈ ball (0:ℂ) 1 := by
    unfold PlanarDiskMoments.uniformDisk PlanarDiskMoments.diskV PlanarDiskMoments.disk
    exact Measure.ae_smul_measure (ae_restrict_mem isOpen_ball.measurableSet) _
  apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet {z : ℂ × ℂ | ‖z.1-z.2‖ ≤ 2} by
    exact measurableSet_le (by fun_prop) (by fun_prop))).2
  filter_upwards [hm] with x hx
  filter_upwards [hm] with y hy
  have h₁ : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
  have h₂ : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
  exact (norm_sub_le x y).trans (by linarith)

theorem sin_cube_integral : (∫ x : ℝ in 0..Real.pi, Real.sin x^3) = 4/3 := by
  change (∫ x : ℝ in 0..Real.pi, Real.sin x^(1+2:ℕ)) = _
  rw [integral_sin_pow]
  norm_num [integral_sin]

/-- Exact mean distance for independent draws from the unit disk. -/
theorem unitDisk_exact_mean :
    (∫ z : ℂ × ℂ, ‖z.1-z.2‖
      ∂PlanarDiskMoments.uniformDisk.prod PlanarDiskMoments.uniformDisk) = 128/(45*Real.pi) := by
  let _ : IsProbabilityMeasure PlanarDiskMoments.uniformDisk := by
    rw [unitDisk_to_normalized]
    exact VarianceCut.planar_normalized_disk_probability
  let _ := radialLaw_prob
  let _ := angleLaw_prob
  let μ := PlanarDiskMoments.uniformDisk.prod PlanarDiskMoments.uniformDisk
  let ν := radialLaw.prod angleLaw
  have hf : AEMeasurable (fun z : ℂ × ℂ => ‖z.1-z.2‖^2) μ :=
    (show Measurable (fun z : ℂ × ℂ => ‖z.1-z.2‖^2) by fun_prop).aemeasurable
  have hg : AEMeasurable (fun p : ℝ × ℝ => modelDist p^2) ν :=
    (show Measurable (fun p : ℝ × ℝ => modelDist p^2) by unfold modelDist; fun_prop).aemeasurable
  have hfb : ∀ᵐ z ∂μ, ‖z.1-z.2‖^2 ∈ Icc (0:ℝ) 4 := by
    filter_upwards [unitDisk_adist_le_two] with z hz
    refine ⟨sq_nonneg _, ?_⟩
    calc
      _ ≤ (2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      _ = 4 := by norm_num
  have hgb : ∀ᵐ p ∂ν, modelDist p^2 ∈ Icc (0:ℝ) 4 := by
    filter_upwards [modelDist_nonneg_le_two] with p hp
    refine ⟨sq_nonneg _, ?_⟩
    calc
      _ ≤ (2:ℝ)^2 := pow_le_pow_left₀ hp.1 hp.2 2
      _ = 4 := by norm_num
  have h := integral_sqrt_eq_of_pow_moments hf hg hfb hgb (by
    intro n
    simp only [← pow_mul]
    change (∫ z, ‖z.1-z.2‖^(2*n) ∂PlanarDiskMoments.uniformDisk.prod PlanarDiskMoments.uniformDisk)
      = ∫ p, modelDist p^(2*n) ∂radialLaw.prod angleLaw
    rw [disk_moment_simplified, model_moment_simplified])
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  change (∫ z, ‖z.1-z.2‖ ∂PlanarDiskMoments.uniformDisk.prod PlanarDiskMoments.uniformDisk) =
    ∫ p, Real.sqrt (modelDist p^2) ∂radialLaw.prod angleLaw at h
  rw [h]
  calc
    _ = ∫ p, modelDist p ∂radialLaw.prod angleLaw := by
      apply integral_congr_ae
      filter_upwards [modelDist_nonneg_le_two] with p hp
      exact Real.sqrt_sq hp.1
    _ = _ := by
      have hh := modelDist_pow 1
      norm_num only [Nat.reduceAdd, pow_one, Nat.cast_one] at hh
      rw [sin_cube_integral] at hh
      rw [hh]
      field_simp [Real.pi_ne_zero]
      all_goals ring

theorem unitDisk_exact_variance :
    VarianceCut.pairDistanceVariance PlanarDiskMoments.uniformDisk =
      1-(128/(45*Real.pi))^2 := by
  unfold VarianceCut.pairDistanceVariance VarianceCut.innerSpaceMean
  rw [unitDisk_exact_mean]
  have h := disk_moment_simplified 1
  norm_num at h
  rw [h]

end DiskMeanProof

#print axioms DiskMeanProof.unitDisk_exact_mean
#print axioms DiskMeanProof.unitDisk_exact_variance

open MeasureTheory Set Metric
open scoped ENNReal
namespace DiskMeanProof

noncomputable def planarC2 : ℝ := (1-(128/(45*Real.pi))^2)/Real.pi

theorem closedDisk_pairDistanceVariance_exact (r : ℝ) (hr : 0 < r) :
    VarianceCut.pairDistanceVariance (VarianceCut.planarUniformOn (closedBall 0 r)) =
      r^2 * (1-(128/(45*Real.pi))^2) := by
  let ν := VarianceCut.planarUniformOn (closedBall 0 r)
  have hv : (volume : Measure ℂ) (closedBall (0:ℂ) r) = ENNReal.ofReal (Real.pi*r^2) := by
    rw [Measure.addHaar_closedBall' volume 0 hr.le, Complex.finrank_real_complex,
      VarianceCut.planar_closed_unit_disk_volume, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]
  let _ : IsProbabilityMeasure ν := VarianceCut.planarUniformOn_probability _
    (Metric.measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne
  have hm : ν.map (fun z : ℂ => r⁻¹ • z) = PlanarDiskMoments.uniformDisk := by
    change (VarianceCut.planarUniformOn (closedBall 0 r)).map (fun z : ℂ => r⁻¹ • z) = _
    rw [VarianceCut.planarUniformOn, hv, ← Measure.restrict_smul, unitDisk_to_normalized]
    exact VarianceCut.planar_map_radius_to_unit_disk hr
  have eq := VarianceCut.pairDistanceVariance_map_positive_smul ν (inv_pos.mpr hr)
  rw [hm, unitDisk_exact_variance] at eq
  change VarianceCut.pairDistanceVariance ν = _
  rw [inv_pow] at eq
  have hd : VarianceCut.pairDistanceVariance ν / r^2 = 1-(128/(45*Real.pi))^2 := by
    rw [div_eq_mul_inv, mul_comm]
    exact eq.symm
  calc
    _ = (VarianceCut.pairDistanceVariance ν / r^2) * r^2 := by field_simp
    _ = _ := by rw [hd, mul_comm]

/-- The numerically explicit sharp planar coefficient in Steinerberger §28. -/
theorem sharp_planar_c2 (S : Set ℂ)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞) :
    ENNReal.ofReal (planarC2 * (volume : Measure ℂ).real S) ≤
      VarianceCut.extendedPairDistanceVariance (VarianceCut.planarUniformOn S) := by
  classical
  let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
  have hq : 0 < (volume : Measure ℂ).real S / Real.pi :=
    div_pos (ENNReal.toReal_pos hS0 hST) Real.pi_pos
  have hr : 0 < r := Real.sqrt_pos.2 hq
  let B := closedBall (0:ℂ) r
  let ν := VarianceCut.planarUniformOn B
  let _ : IsProbabilityMeasure ν := VarianceCut.planarUniformOn_probability _
    (Metric.measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne
  have hν : Integrable (fun z : ℂ => ‖z‖^2) ν := by
    have hC : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
    exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).smul_measure
      (ENNReal.inv_ne_top.mpr (Metric.measure_closedBall_pos volume _ hr).ne')
  have q := VarianceCut.planar_finite_area_set_disk_extended_variance S hS0 hST
  change VarianceCut.extendedPairDistanceVariance ν ≤ _ at q
  rw [VarianceCut.extendedPairDistanceVariance, if_pos
      (VarianceCut.pair_second_moment_of_coordinate_second hν)] at q
  have exactDisk := closedDisk_pairDistanceVariance_exact r hr
  change VarianceCut.pairDistanceVariance ν = _ at exactDisk
  rw [exactDisk, show r^2 = (volume : Measure ℂ).real S / Real.pi from Real.sq_sqrt hq.le] at q
  have hs : planarC2 * (volume : Measure ℂ).real S =
      ((volume : Measure ℂ).real S / Real.pi) * (1-(128/(45*Real.pi))^2) := by
    unfold planarC2
    ring
  rwa [← hs] at q

end DiskMeanProof
#print axioms DiskMeanProof.closedDisk_pairDistanceVariance_exact
#print axioms DiskMeanProof.sharp_planar_c2


open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal
namespace DiskMeanProof

/-- Sharp planar distance-variance inequality and all equality cases, using
Mathlib's extended variance. The area need not be supported in a bounded set. -/
theorem planar_area_evariance_sharp_iff (S : Set ℂ) (hS : MeasurableSet S)
    (hS0 : (volume : Measure ℂ) S ≠ 0) (hST : (volume : Measure ℂ) S ≠ ∞) :
    let α := VarianceCut.planarUniformOn S
    let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
    let bound := ENNReal.ofReal (planarC2 * (volume : Measure ℂ).real S)
    let value := evariance (fun p : ℂ × ℂ => ‖p.1-p.2‖) (α.prod α)
    bound ≤ value ∧
      (bound = value ↔ ∃ a : ℂ, S =ᵐ[(volume : Measure ℂ)] closedBall a r) := by
  let α := VarianceCut.planarUniformOn S
  let r := Real.sqrt ((volume : Measure ℂ).real S / Real.pi)
  let ν := VarianceCut.planarUniformOn (closedBall 0 r)
  have hq : 0 < (volume : Measure ℂ).real S / Real.pi :=
    div_pos (ENNReal.toReal_pos hS0 hST) Real.pi_pos
  have hr : 0 < r := Real.sqrt_pos.2 hq
  let _ : IsProbabilityMeasure α := VarianceCut.planarUniformOn_probability S hS0 hST
  let _ : IsProbabilityMeasure ν := VarianceCut.planarUniformOn_probability _
    (Metric.measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne
  have hν : Integrable (fun z : ℂ => ‖z‖^2) ν := by
    have hC : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
    exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).smul_measure
      (ENNReal.inv_ne_top.mpr (Metric.measure_closedBall_pos volume _ hr).ne')
  have hd : VarianceCut.extendedPairDistanceVariance ν =
      ENNReal.ofReal (planarC2 * (volume : Measure ℂ).real S) := by
    rw [VarianceCut.extendedPairDistanceVariance, if_pos
      (VarianceCut.pair_second_moment_of_coordinate_second hν)]
    have hx := closedDisk_pairDistanceVariance_exact r hr
    change VarianceCut.pairDistanceVariance ν = _ at hx
    rw [hx, show r^2 = (volume : Measure ℂ).real S / Real.pi from Real.sq_sqrt hq.le]
    congr 1
    unfold planarC2
    ring
  dsimp only
  rw [VarianceCut.evariance_eq_extendedPairDistanceVariance]
  refine ⟨sharp_planar_c2 S hS0 hST, ?_⟩
  rw [← hd]
  exact VarianceCut.planar_finite_area_set_disk_extended_variance_eq_iff S hS hS0 hST

end DiskMeanProof
#print axioms DiskMeanProof.planar_area_evariance_sharp_iff


end NativeLow
