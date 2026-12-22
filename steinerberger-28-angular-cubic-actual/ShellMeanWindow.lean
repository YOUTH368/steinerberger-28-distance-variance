import ShellMeanProduct
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace ShellMeanIntegral

open MeasureTheory ShellMeanAngular ShellMeanProduct

variable {α : Type*} [MeasurableSpace α]

/-- Integration of the actual cubic angular polynomial against iid copies
of any nonnegative logarithmic-radius variable having bounded moments. -/
theorem integrated_cubic_mean_remainder (μ : Measure α) [IsProbabilityMeasure μ]
    (L : α → ℝ) (hL : ∀ᵐ p : α × α ∂μ.prod μ, 0 ≤ L p.1 ∧ 0 ≤ L p.2)
    (hInt : ∀ k : ℕ, k ≤ 3 → Integrable (fun x => L x ^ k) μ)
    (hMom : ∀ k : ℕ, k ≤ 3 →
      0 ≤ ∫ x, L x ^ k ∂μ ∧ ∫ x, L x ^ k ∂μ ≤ (k.factorial : ℝ))
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hKernel : Integrable (fun p : α × α =>
      Real.sqrt ((Real.exp (-(2*(t*L p.1)))+Real.exp (-(2*(t*L p.2))))/2) *
        cubicFactor t (contrast (t*L p.1) (t*L p.2))) (μ.prod μ)) :
    let j₁ := ∫ x, L x ∂μ
    let j₂ := ∫ x, L x ^ 2 ∂μ
    |(∫ p : α × α,
        Real.sqrt ((Real.exp (-(2*(t*L p.1)))+Real.exp (-(2*(t*L p.2))))/2) *
          cubicFactor t (contrast (t*L p.1) (t*L p.2)) ∂μ.prod μ) -
      (1-t*(j₁+1/8)+t^2*(3*j₂/4-j₁^2/4+j₁/8-15/128))| ≤ 68*t^3 := by
  dsimp only
  let j (k : ℕ) := ∫ x, L x ^ k ∂μ
  let m (a b : ℕ) (p : α × α) := L p.1 ^ a * L p.2 ^ b
  have hI (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
      Integrable (m a b) (μ.prod μ) := by
    simpa only [m, smul_eq_mul] using (hInt a ha).smul_prod (hInt b hb)
  have hJ (a b : ℕ) : ∫ p, m a b p ∂μ.prod μ = j a * j b :=
    integral_prod_mul (μ := μ) (ν := μ) (fun x => L x ^ a) (fun x => L x ^ b)
  have hj0 : j 0 = 1 := by simp [j,Measure.real]
  have hj1 : j 1 = ∫ x, L x ∂μ := by simp [j]
  have hb1 : 0 ≤ j 1 ∧ j 1 ≤ 1 := by simpa [j, Nat.factorial] using hMom 1 (by decide)
  have hb2 : 0 ≤ j 2 ∧ j 2 ≤ 2 := by simpa [j, Nat.factorial] using hMom 2 (by decide)
  have hb3 : 0 ≤ j 3 ∧ j 3 ≤ 6 := by simpa [j, Nat.factorial] using hMom 3 (by decide)
  let S (p : α × α) := L p.1 + L p.2
  let Q (p : α × α) := (L p.1 ^ 2 + L p.2 ^ 2)/2 - S p ^ 2/8
  let T (p : α × α) := 1-t*S p/2-t/8+t^2*(Q p+S p/16-15/128)
  let R (p : α × α) := t^3*(2+3*S p^2+2*S p^3)
  let F (p : α × α) :=
      Real.sqrt ((Real.exp (-(2*(t*L p.1)))+Real.exp (-(2*(t*L p.2))))/2) *
        cubicFactor t (contrast (t*L p.1) (t*L p.2))
  change |(∫ p, F p ∂μ.prod μ) -
    (1-t*( (∫ x,L x ∂μ)+1/8)+t^2*(3*(∫ x,L x^2 ∂μ)/4-(∫ x,L x ∂μ)^2/4+
      (∫ x,L x ∂μ)/8-15/128))| ≤ _
  have hs1 : S = fun p => m 1 0 p + m 0 1 p := by funext p; simp [S,m]
  have hs2 : (fun p => S p^2) = fun p => m 2 0 p + 2*m 1 1 p + m 0 2 p := by
    funext p; simp [S,m]; ring
  have hs3 : (fun p => S p^3) = fun p =>
      m 3 0 p + 3*m 2 1 p + 3*m 1 2 p + m 0 3 p := by
    funext p; simp [S,m]; ring
  have hSI : Integrable S (μ.prod μ) := by
    rw [hs1]; exact (hI 1 0 (by decide) (by decide)).add (hI 0 1 (by decide) (by decide))
  have hS2I : Integrable (fun p => S p^2) (μ.prod μ) := by
    rw [hs2]
    exact ((hI 2 0 (by decide) (by decide)).add ((hI 1 1 (by decide) (by decide)).const_mul 2)).add (hI 0 2 (by decide) (by decide))
  have hS3I : Integrable (fun p => S p^3) (μ.prod μ) := by
    rw [hs3]
    exact (((hI 3 0 (by decide) (by decide)).add ((hI 2 1 (by decide) (by decide)).const_mul 3)).add
      ((hI 1 2 (by decide) (by decide)).const_mul 3)).add (hI 0 3 (by decide) (by decide))
  have hSIval : ∫ p, S p ∂μ.prod μ = 2*j 1 := by
    rw [hs1,integral_add (hI 1 0 (by decide) (by decide)) (hI 0 1 (by decide) (by decide)),hJ,hJ,hj0]
    ring
  have hS2val : ∫ p, S p^2 ∂μ.prod μ = 2*j 2 + 2*j 1^2 := by
    erw [hs2, integral_add ((hI 2 0 (by decide) (by decide)).add ((hI 1 1 (by decide) (by decide)).const_mul 2)) (hI 0 2 (by decide) (by decide)),
      integral_add (hI 2 0 (by decide) (by decide)) ((hI 1 1 (by decide) (by decide)).const_mul 2),
      integral_const_mul,hJ,hJ,hJ,hj0]
    ring
  have hS3val : ∫ p, S p^3 ∂μ.prod μ = 2*j 3 + 6*j 1*j 2 := by
    erw [hs3, integral_add (((hI 3 0 (by decide) (by decide)).add ((hI 2 1 (by decide) (by decide)).const_mul 3)).add ((hI 1 2 (by decide) (by decide)).const_mul 3)) (hI 0 3 (by decide) (by decide)),
      integral_add ((hI 3 0 (by decide) (by decide)).add ((hI 2 1 (by decide) (by decide)).const_mul 3)) ((hI 1 2 (by decide) (by decide)).const_mul 3),
      integral_add (hI 3 0 (by decide) (by decide)) ((hI 2 1 (by decide) (by decide)).const_mul 3),
      integral_const_mul, integral_const_mul,hJ,hJ,hJ,hJ,hj0]
    ring
  have hQeq : Q = fun p => (1/2:ℝ)*(m 2 0 p+m 0 2 p)-(1/8:ℝ)*(S p^2) := by
    funext p; simp [Q,m]; ring
  have hQI : Integrable Q (μ.prod μ) := by
    rw [hQeq]
    exact (((hI 2 0 (by decide) (by decide)).add (hI 0 2 (by decide) (by decide))).const_mul _).sub (hS2I.const_mul _)
  have hQval : ∫ p, Q p ∂μ.prod μ = 3*j 2/4-j 1^2/4 := by
    erw [hQeq, integral_sub (((hI 2 0 (by decide) (by decide)).add (hI 0 2 (by decide) (by decide))).const_mul _) (hS2I.const_mul _),
      integral_const_mul, integral_const_mul, integral_add (hI 2 0 (by decide) (by decide)) (hI 0 2 (by decide) (by decide)),hJ,hJ,hj0,hS2val]
    ring
  have hTeq : T = fun p => (1-t/8-15*t^2/128)+(-t/2+t^2/16)*S p+t^2*Q p := by
    funext p; dsimp [T]; ring
  have hTI : Integrable T (μ.prod μ) := by
    rw [hTeq]; exact ((integrable_const _).add (hSI.const_mul _)).add (hQI.const_mul _)
  have hTval : ∫ p, T p ∂μ.prod μ =
      1-t*(j 1+1/8)+t^2*(3*j 2/4-j 1^2/4+j 1/8-15/128) := by
    erw [hTeq, integral_add ((integrable_const _).add (hSI.const_mul _)) (hQI.const_mul _),
      integral_add (integrable_const _) (hSI.const_mul _),integral_const_mul,integral_const_mul,integral_const,
      hSIval,hQval]
    simp [Measure.real]
    ring
  have hReq : R = fun p => 2*t^3+3*t^3*(S p^2)+2*t^3*(S p^3) := by
    funext p; dsimp [R]; ring
  have hRI : Integrable R (μ.prod μ) := by
    rw [hReq]; exact ((integrable_const _).add (hS2I.const_mul _)).add (hS3I.const_mul _)
  have hRval : ∫ p, R p ∂μ.prod μ ≤ 68*t^3 := by
    erw [hReq, integral_add ((integrable_const _).add (hS2I.const_mul _)) (hS3I.const_mul _),
      integral_add (integrable_const _) (hS2I.const_mul _), integral_const (2*t^3),
      integral_const_mul (3*t^3) (fun p => S p^2), integral_const_mul (2*t^3) (fun p => S p^3), hS2val,hS3val]
    simp [Measure.real]
    have hj12 : j 1^2 ≤ 1 := by nlinarith [mul_nonneg hb1.1 (sub_nonneg.mpr hb1.2)]
    have hj12' : j 1*j 2 ≤ 2 := by nlinarith [mul_nonneg hb2.1 (sub_nonneg.mpr hb1.2)]
    have h : 2+3*(2*j 2+2*j 1^2)+2*(2*j 3+6*j 1*j 2) ≤ 68 := by linarith [hb2.2,hb3.2]
    nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg ht 3)]
  have hPoint : ∀ᵐ p ∂μ.prod μ, ‖F p-T p‖ ≤ R p := by
    filter_upwards [hL] with p hp
    rw [Real.norm_eq_abs]
    exact normalized_cubic_mean_remainder t (L p.1) (L p.2) ht ht1 hp.1 hp.2
  have hBound := (norm_integral_le_of_norm_le hRI hPoint).trans hRval
  rw [integral_sub hKernel hTI, Real.norm_eq_abs,hTval,hj1] at hBound
  exact hBound

#print axioms integrated_cubic_mean_remainder

end ShellMeanIntegral

namespace ShellMeanWindow

open MeasureTheory Set ShellMeanAngular ShellMeanIntegral

noncomputable section

/-- Probability measure on a unit-width radial volume window. -/
def window (u : ℝ) : Measure ℝ := volume.restrict (Ioc u (u+1))

instance window_probability (u : ℝ) : IsProbabilityMeasure (window u) := by
  constructor
  rw [window,Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

/-- The normalized cubic kernel, before angular approximation error is added. -/
def normalizedKernel (t : ℝ) (L : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt ((Real.exp (-(2*(t*L p.1)))+Real.exp (-(2*(t*L p.2))))/2) *
    cubicFactor t (contrast (t*L p.1) (t*L p.2))

private theorem cubicFactor_bounds {t c : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ cubicFactor t c ∧ cubicFactor t c ≤ 1 := by
  have hA : 0 ≤ t*c/8 := by positivity
  have hB : 0 ≤ 15*t^2*c^2/(128*(1+2*t)) := by positivity
  have hC : 0 ≤ 315*t^3*c^3/(1024*(1+2*t)*(1+4*t)) := by positivity
  have hA1 : t*c/8 ≤ 1/8 := by
    linarith [mul_le_mul_of_nonneg_right ht1 hc]
  have ht2 : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 2
  have ht3 : t^3 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 3
  have hc2 : c^2 ≤ 1 := by simpa using pow_le_pow_left₀ hc hc1 2
  have hc3 : c^3 ≤ 1 := by simpa using pow_le_pow_left₀ hc hc1 3
  have hB1 : 15*t^2*c^2/(128*(1+2*t)) ≤ 15/128 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg c)]
  have hC1 : 315*t^3*c^3/(1024*(1+2*t)*(1+4*t)) ≤ 315/1024 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right ht3 (pow_nonneg hc 3), sq_nonneg t]
  unfold cubicFactor
  constructor <;> linarith

/-- The integrable normalized cubic kernel is bounded between zero and one
a.e. on a nonnegative logarithmic volume window. -/
theorem normalizedKernel_integrable (u t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (L : ℝ → ℝ) (hMeas : Measurable L)
    (hL : ∀ v ∈ Ioc u (u+1), 0 ≤ L v) :
    Integrable (normalizedKernel t L) ((window u).prod (window u)) := by
  have hm : Measurable (normalizedKernel t L) := by
    unfold normalizedKernel cubicFactor contrast
    fun_prop
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  have hMem : ∀ᵐ p : ℝ × ℝ ∂(window u).prod (window u),
      p ∈ (Ioc u (u+1)) ×ˢ (Ioc u (u+1)) := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)]
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc u (u+1)) measurableSet_Ioc] with v hv
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc u (u+1)) measurableSet_Ioc] with w hw
    exact ⟨hv,hw⟩
  filter_upwards [hMem] with p hp
  have hLp1 := hL p.1 hp.1
  have hLp2 := hL p.2 hp.2
  have h1 : Real.exp (-(2*(t*L p.1))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h2 : Real.exp (-(2*(t*L p.2))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hr1 : Real.sqrt ((Real.exp (-(2*(t*L p.1)))+Real.exp (-(2*(t*L p.2))))/2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith)
  have hc := contrast_bounds (t*L p.1) (t*L p.2)
  have hB := cubicFactor_bounds ht ht1 hc.1 hc.2.1
  rw [Real.norm_eq_abs]
  unfold normalizedKernel
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB.1)]
  exact (mul_le_mul_of_nonneg_right hr1 hB.1).trans (by simpa using hB.2)

/-- Exact product-measure integration of the normalized cubic angular-polynomial
kernel on the unit volume window, reduced to its first two log moments. -/
theorem normalized_window_cubic_remainder (u t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (L : ℝ → ℝ) (hMeas : Measurable L)
    (hL : ∀ v ∈ Ioc u (u+1), 0 ≤ L v)
    (hInt : ∀ k : ℕ, k ≤ 3 → IntervalIntegrable (fun v => L v ^ k) volume u (u+1))
    (hMom : ∀ k : ℕ, k ≤ 3 →
      0 ≤ ∫ v in u..u+1, L v ^ k ∧ (∫ v in u..u+1, L v ^ k) ≤ (k.factorial : ℝ)) :
    let J1 := ∫ v in u..u+1, L v
    let J2 := ∫ v in u..u+1, L v ^ 2
    |(∫ v in u..u+1, ∫ w in u..u+1, normalizedKernel t L (v,w)) -
        (1-t*(J1+1/8)+t^2*(3*J2/4-J1^2/4+J1/8-15/128))| ≤ 68*t^3 := by
  dsimp only
  have hab : u ≤ u+1 := by linarith
  have hMem : ∀ᵐ p : ℝ × ℝ ∂(window u).prod (window u),
      p ∈ (Ioc u (u+1)) ×ˢ (Ioc u (u+1)) := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)]
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc u (u+1)) measurableSet_Ioc] with v hv
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc u (u+1)) measurableSet_Ioc] with w hw
    exact ⟨hv,hw⟩
  have hLL : ∀ᵐ p : ℝ × ℝ ∂(window u).prod (window u), 0 ≤ L p.1 ∧ 0 ≤ L p.2 := by
    filter_upwards [hMem] with p hp using ⟨hL p.1 hp.1,hL p.2 hp.2⟩
  have hInt' (k : ℕ) (hk : k ≤ 3) : Integrable (fun v => L v ^ k) (window u) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hInt k hk)
  have hMom' (k : ℕ) (hk : k ≤ 3) : 0 ≤ (∫ v, L v ^ k ∂window u) ∧
      (∫ v, L v ^ k ∂window u) ≤ (k.factorial : ℝ) := by
    simpa only [intervalIntegral.integral_of_le hab,window] using hMom k hk
  have hKernel := normalizedKernel_integrable u t ht ht1 L hMeas hL
  have h := integrated_cubic_mean_remainder (window u) L hLL hInt' hMom' t ht ht1 hKernel
  dsimp only at h
  change |(∫ p, normalizedKernel t L p ∂(window u).prod (window u)) -
      (1-t*((∫ v,L v ∂window u)+1/8)+t^2*(3*(∫ v,L v^2 ∂window u)/4-
        (∫ v,L v ∂window u)^2/4+(∫ v,L v ∂window u)/8-15/128))| ≤ 68*t^3 at h
  rw [integral_prod _ hKernel] at h
  simpa only [intervalIntegral.integral_of_le hab,window] using h

#print axioms normalizedKernel_integrable
#print axioms normalized_window_cubic_remainder

end

end ShellMeanWindow
