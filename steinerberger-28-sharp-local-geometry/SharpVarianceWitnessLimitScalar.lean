/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
set_option warningAsError true
noncomputable section
open Filter Metric
open scoped Topology

namespace SharpVarianceLocal

/-- Scalar scaled bound corresponding to the native two-sided variance
remainder. The constant term is arbitrarily small with ε, and all other
terms vanish as h→0 when A>2. -/
theorem variance_remainder_scaled_bound {A h C M l R ε G Δ X : ℝ}
    (hA : 2<A) (hh : 0<h) (hh₁ : h≤1)
    (hC : 0≤C) (hM : 0≤M) (hl : 0≤l) (hR : 0≤R)
    (hε : 0≤ε) (hε₁ : ε≤1)
    (hG₀ : 0≤G) (hG : G≤ C*h^A)
    (hΔ : |Δ|≤C*h^(A-1))
    (hX : |X|≤2*M*(2*ε*G+4*R*Δ^2)+(l*G+(2*ε*G+4*R*Δ^2))^2) :
    |X/h^A| ≤ 4*M*ε*C + 8*M*R*C^2*h^(A-2) +
      (((l+2)*C+4*R*C^2)^2)*h^A := by
  have hp : 0<h^A := Real.rpow_pos_of_pos hh _
  have hp₁ : 0<h^(A-1:ℝ) := Real.rpow_pos_of_pos hh _
  have hΔ₂ : Δ^2≤C^2*(h^(A-1:ℝ))^2 := by
    rw [← sq_abs Δ, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
  have hPowSq : (h^(A-1:ℝ))^2 = h^(2*A-2:ℝ) := by
    rw [← Real.rpow_natCast (h^(A-1:ℝ)) 2, ← Real.rpow_mul hh.le]
    congr 1
    ring
  have hPowSmall : (h^(A-1:ℝ))^2≤h^A := by
    rw [hPowSq]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh₁ (by linarith)
  let F := 2*ε*G+4*R*Δ^2
  let Q := (l+2)*C+4*R*C^2
  have hF₀ : 0≤F := by unfold F; positivity
  have hF : F≤(2*ε*C)*h^A+4*R*C^2*(h^(A-1:ℝ))^2 := by
    unfold F
    calc
      _ ≤ 2*ε*(C*h^A)+4*R*(C^2*(h^(A-1:ℝ))^2) :=
        add_le_add (mul_le_mul_of_nonneg_left hG (by positivity))
          (mul_le_mul_of_nonneg_left hΔ₂ (by positivity))
      _ = _ := by ring
  have hFsmall : F≤(2*C+4*R*C^2)*h^A := by
    have h₁ : (2*ε*C)≤2*C := by
      have hhC := mul_le_mul_of_nonneg_right hε₁ hC
      linarith
    calc
      _ ≤ _ := hF
      _ ≤ (2*C)*h^A+4*R*C^2*h^A :=
        add_le_add (mul_le_mul_of_nonneg_right h₁ hp.le)
          (mul_le_mul_of_nonneg_left hPowSmall (by positivity))
      _ = _ := by ring
  have hMGF : l*G+F≤Q*h^A := by
    calc
      _ ≤ l*(C*h^A)+(2*C+4*R*C^2)*h^A :=
        add_le_add (mul_le_mul_of_nonneg_left hG hl) hFsmall
      _ = _ := by unfold Q; ring
  have hMGF₀ : 0≤l*G+F := add_nonneg (mul_nonneg hl hG₀) hF₀
  have hMGF₂ : (l*G+F)^2≤Q^2*(h^A)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hMGF₀ hMGF 2
  have hX' : |X|≤2*M*((2*ε*C)*h^A+4*R*C^2*(h^(A-1:ℝ))^2)+Q^2*(h^A)^2 := by
    change |X|≤2*M*F+(l*G+F)^2 at hX
    exact hX.trans (add_le_add (mul_le_mul_of_nonneg_left hF (by positivity)) hMGF₂)
  have hPowDiv : (h^(A-1:ℝ))^2/h^A=h^(A-2:ℝ) := by
    rw [hPowSq,← Real.rpow_sub hh]
    congr 1; ring
  rw [abs_div,abs_of_pos hp]
  calc
    _ ≤ (2*M*((2*ε*C)*h^A+4*R*C^2*(h^(A-1:ℝ))^2)+Q^2*(h^A)^2)/h^A :=
      div_le_div_of_nonneg_right hX' hp.le
    _ = 4*M*ε*C+8*M*R*C^2*((h^(A-1:ℝ))^2/h^A)+Q^2*h^A := by
      field_simp [hp.ne']
      ring
    _ = _ := by rw [hPowDiv]

/-- Filter limit of the scalar variance remainder: the local two-sided
estimate for each ε>0 implies that the scaled error vanishes. -/
theorem variance_remainder_scaled_tendsto_zero
    {ι : Type*} {f : Filter ι} {h G Δ X : ι→ℝ} {A C M l R : ℝ}
    (hA : 2<A) (hC : 0≤C) (hM : 0≤M) (hl : 0≤l) (hR : 0≤R)
    (hh : Tendsto h f (𝓝 0))
    (hBounds : ∀ᶠ i in f, 0<h i ∧ 0≤G i ∧ G i≤C*(h i)^A ∧
      |Δ i|≤C*(h i)^(A-1))
    (hErr : ∀ ε : ℝ, 0<ε → ∀ᶠ i in f,
      |X i|≤2*M*(2*ε*G i+4*R*(Δ i)^2)+(l*G i+(2*ε*G i+4*R*(Δ i)^2))^2) :
    Tendsto (fun i => X i/(h i)^A) f (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := min 1 (η/(8*(M+1)*(C+1)))
  have hε : 0<ε := lt_min zero_lt_one (div_pos hη (by positivity))
  have hε₁ : ε≤1 := min_le_left _ _
  have hε₂ : ε≤η/(8*(M+1)*(C+1)) := min_le_right _ _
  have hεSmall : 4*M*ε*C≤η/2 := by
    have hh₁ := (le_div_iff₀ (by positivity : 0<8*(M+1)*(C+1))).mp hε₂
    nlinarith [mul_nonneg hM hε.le,mul_nonneg hC hε.le]
  have hhSmall : ∀ᶠ i in f, h i≤1 :=
    ((tendsto_order.1 hh).2 1 zero_lt_one).mono fun _ hi => hi.le
  have hT₁ : Tendsto (fun i => (h i)^(A-2:ℝ)) f (𝓝 0) :=
    hh.rpow_const_nhds_zero (by linarith)
  have hT₂ : Tendsto (fun i => (h i)^A) f (𝓝 0) :=
    hh.rpow_const_nhds_zero (by linarith)
  let Q := (l+2)*C+4*R*C^2
  have hRest : Tendsto (fun i => 8*M*R*C^2*(h i)^(A-2)+Q^2*(h i)^A) f (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hT₁.const_mul (8*M*R*C^2)).add (hT₂.const_mul (Q^2))
  have hSmall := (tendsto_order.1 hRest).2 (η/2) (by linarith)
  filter_upwards [hBounds,hErr ε hε,hhSmall,hSmall] with i hi hEi hhi hsi
  have hSC := variance_remainder_scaled_bound hA hi.1 hhi hC hM hl hR hε.le hε₁
    hi.2.1 hi.2.2.1 hi.2.2.2 hEi
  rw [Real.dist_eq,sub_zero]
  unfold Q at hsi
  linarith only [hSC,hεSmall,hsi]

/-- Actual coefficient transfer in scalar form. -/
theorem variance_scaled_limit_from_moment
    {ι : Type*} {f : Filter ι} {h G Δ W : ι→ℝ} {A C M l R D : ℝ}
    (hA : 2<A) (hC : 0≤C) (hM : 0≤M) (hl : 0≤l) (hR : 0≤R)
    (hh : Tendsto h f (𝓝 0))
    (hBounds : ∀ᶠ i in f, 0<h i ∧ 0≤G i ∧ G i≤C*(h i)^A ∧
      |Δ i|≤C*(h i)^(A-1))
    (hErr : ∀ ε : ℝ, 0<ε → ∀ᶠ i in f,
      |W i-(2-2*M*l)*G i|≤
        2*M*(2*ε*G i+4*R*(Δ i)^2)+(l*G i+(2*ε*G i+4*R*(Δ i)^2))^2)
    (hRaw : Tendsto (fun i => G i/(h i)^A) f (𝓝 D)) :
    Tendsto (fun i => W i/(h i)^A) f (𝓝 ((2-2*M*l)*D)) := by
  have hrem := variance_remainder_scaled_tendsto_zero hA hC hM hl hR hh hBounds hErr
  have hsum := (hRaw.const_mul (2-2*M*l)).add hrem
  rw [add_zero] at hsum
  convert hsum using 1
  funext i
  ring

#print axioms variance_remainder_scaled_bound
#print axioms variance_remainder_scaled_tendsto_zero
#print axioms variance_scaled_limit_from_moment
end SharpVarianceLocal
