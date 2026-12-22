/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
namespace ShellThirdLipschitzTransfer

/-- Uniform size and parameter-Lipschitz bounds, simultaneously for all
indices in I and parameters in J. -/
def Controlled (I : Set ℕ) (J : Set ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ (∀ n∈I, ∀ u∈J, |f n u| ≤ K) ∧
    ∀ n∈I, ∀ u∈J, ∀ v∈J, |f n u - f n v| ≤ K*|u-v|

variable {I : Set ℕ} {J : Set ℝ} {f g : ℕ → ℝ → ℝ}

theorem controlled_const (x : ℝ) : Controlled I J (fun _ _ => x) := by
  refine ⟨|x|,abs_nonneg _,?_,?_⟩
  · intros; rfl
  · intros; simp only [sub_self,abs_zero]; positivity

theorem Controlled.add (hf : Controlled I J f) (hg : Controlled I J g) :
    Controlled I J (fun n u => f n u + g n u) := by
  obtain ⟨K,hK,hF,hFL⟩ := hf
  obtain ⟨L,hL,hG,hGL⟩ := hg
  refine ⟨K+L,add_nonneg hK hL,?_,?_⟩
  · intro n hn u hu
    exact (abs_add_le _ _).trans (add_le_add (hF n hn u hu) (hG n hn u hu))
  · intro n hn u hu v hv
    rw [show f n u+g n u-(f n v+g n v)=(f n u-f n v)+(g n u-g n v) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hFL n hn u hu v hv) (hGL n hn u hu v hv))

theorem Controlled.neg (hf : Controlled I J f) :
    Controlled I J (fun n u => -f n u) := by
  obtain ⟨K,hK,hF,hFL⟩ := hf
  refine ⟨K,hK,?_,?_⟩
  · intro n hn u hu
    simpa only [abs_neg] using hF n hn u hu
  · intro n hn u hu v hv
    rw [show -f n u - -f n v = -(f n u-f n v) by ring,abs_neg]
    exact hFL n hn u hu v hv

theorem Controlled.sub (hf : Controlled I J f) (hg : Controlled I J g) :
    Controlled I J (fun n u => f n u - g n u) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Controlled.mul (hf : Controlled I J f) (hg : Controlled I J g) :
    Controlled I J (fun n u => f n u*g n u) := by
  obtain ⟨K,hK,hF,hFL⟩ := hf
  obtain ⟨L,hL,hG,hGL⟩ := hg
  have hKL : 0 ≤ K*L := mul_nonneg hK hL
  refine ⟨2*(K*L),by positivity,?_,?_⟩
  · intro n hn u hu
    rw [abs_mul]
    exact (mul_le_mul (hF n hn u hu) (hG n hn u hu) (abs_nonneg _) hK).trans (by linarith)
  · intro n hn u hu v hv
    rw [show f n u*g n u-f n v*g n v=
      (f n u-f n v)*g n u + f n v*(g n u-g n v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul (hFL n hn u hu v hv) (hG n hn u hu)
      (abs_nonneg _) (mul_nonneg hK (abs_nonneg _))
    have h2 := mul_le_mul (hF n hn v hv) (hGL n hn u hu v hv)
      (abs_nonneg _) hK
    calc
      _ ≤ (K*|u-v|)*L+K*(L*|u-v|) := add_le_add h1 h2
      _ = _ := by ring

theorem Controlled.pow (hf : Controlled I J f) (k : ℕ) :
    Controlled I J (fun n u => f n u^k) := by
  induction k with
  | zero => simpa only [pow_zero] using (controlled_const (I:=I) (J:=J) 1)
  | succ k ih =>
    simpa only [pow_succ] using ih.mul hf

theorem Controlled.congr (hf : Controlled I J f)
    (h : ∀ n∈I, ∀ u∈J, f n u = g n u) : Controlled I J g := by
  obtain ⟨K,hK,hF,hFL⟩ := hf
  refine ⟨K,hK,?_,?_⟩
  · intro n hn u hu
    rw [← h n hn u hu]
    exact hF n hn u hu
  · intro n hn u hu v hv
    rw [← h n hn u hu, ← h n hn v hv]
    exact hFL n hn u hu v hv

theorem controlled_time (t : ℕ → ℝ) (ht : ∀ n∈I, |t n| ≤ 1) :
    Controlled I J (fun n _ => t n) := by
  refine ⟨1,zero_le_one,?_,?_⟩
  · intro n hn u hu
    exact ht n hn
  · intros; simp only [sub_self,abs_zero,one_mul,abs_nonneg]

theorem Controlled.const_mul (hf : Controlled I J f) (c : ℝ) :
    Controlled I J (fun n u => c*f n u) :=
  (controlled_const c).mul hf

/-- Algebraic factorization: normalized variance error divided by t⁴ is
uniformly controlled whenever the cubic moment coefficients and their
scaled errors are controlled. No actual shell identification is assumed. -/
theorem normalized_variance_scaled_residual
    {t : ℕ → ℝ} {a b c A B C mErr sErr M S : ℕ → ℝ → ℝ}
    (ht : ∀ n∈I, |t n| ≤ 1)
    (ha : Controlled I J a) (hb : Controlled I J b)
    (hc : Controlled I J c) (hm : Controlled I J mErr)
    (hs : Controlled I J sErr)
    (hM : ∀ n∈I, ∀ u∈J, M n u = 1+a n u*t n+b n u*(t n)^2+c n u*(t n)^3+(t n)^4*mErr n u)
    (hS : ∀ n∈I, ∀ u∈J, S n u = 1+A n u*t n+B n u*(t n)^2+C n u*(t n)^3+(t n)^4*sErr n u) :
    ∃ r : ℕ → ℝ → ℝ, Controlled I J r ∧ ∀ n∈I,∀ u∈J,
    2*S n u-2*(M n u)^2 =
      2*(A n u-2*a n u)*t n+2*(B n u-2*b n u-(a n u)^2)*(t n)^2+
        2*(C n u-2*c n u-2*a n u*b n u)*(t n)^3+(t n)^4*r n u := by
  let T : ℕ → ℝ → ℝ := fun n _ => t n
  let P : ℕ → ℝ → ℝ := fun n u => 1+a n u*t n+b n u*(t n)^2+c n u*(t n)^3
  have hT : Controlled I J T := controlled_time t ht
  have hP : Controlled I J P := (((controlled_const 1).add (ha.mul hT)).add
    (hb.mul (hT.pow 2))).add (hc.mul (hT.pow 3))
  have hMctrl : Controlled I J M :=
    (hP.add ((hT.pow 4).mul hm)).congr (by intro n hn u hu; exact (hM n hn u hu).symm)
  let W : ℕ → ℝ → ℝ := fun n u =>
    mErr n u*(M n u+P n u)+(b n u)^2+2*a n u*c n u+
    2*b n u*c n u*t n+(c n u)^2*(t n)^2
  have hW : Controlled I J W := by
    exact ((((hm.mul (hMctrl.add hP)).add (hb.pow 2)).add
      ((ha.const_mul 2).mul hc)).add (((hb.const_mul 2).mul hc).mul hT)).add ((hc.pow 2).mul (hT.pow 2))
  refine ⟨fun n u => 2*sErr n u-2*W n u,(hs.const_mul 2).sub (hW.const_mul 2),?_⟩
  intro n hn u hu
  dsimp [W,P]
  rw [hM n hn u hu,hS n hn u hu]
  ring

/-- Outer scale transfer: if R has controlled second-order coefficients
and a controlled t³ remainder, and V a controlled t⁴ remainder, their
product has a controlled t⁴ remainder. -/
theorem unscaled_variance_scaled_residual
    {t : ℕ → ℝ} {L c b R V rErr vErr : ℕ → ℝ → ℝ}
    (ht : ∀ n∈I, |t n| ≤ 1)
    (hL : Controlled I J L) (hc : Controlled I J c) (hb : Controlled I J b)
    (hr : Controlled I J rErr) (hv : Controlled I J vErr)
    (hR : ∀ n∈I, ∀ u∈J, R n u=1+2*L n u*t n+2*(L n u)^2*(t n)^2+(t n)^3*rErr n u)
    (hV : ∀ n∈I, ∀ u∈J, V n u=t n/2+c n u*(t n)^2+b n u*(t n)^3+(t n)^4*vErr n u) :
    ∃ r : ℕ → ℝ → ℝ, Controlled I J r ∧ ∀ n∈I, ∀ u∈J,
      R n u*V n u=t n/2+(c n u+L n u)*(t n)^2+
      (b n u+2*L n u*c n u+(L n u)^2)*(t n)^3+(t n)^4*r n u := by
  let T : ℕ → ℝ → ℝ := fun n _ => t n
  have hT : Controlled I J T := controlled_time t ht
  have hRc : Controlled I J R := by
    apply ((((controlled_const 1).add ((hL.const_mul 2).mul hT)).add
      (((hL.pow 2).const_mul 2).mul (hT.pow 2))).add ((hT.pow 3).mul hr)).congr
    intro n hn u hu
    exact (hR n hn u hu).symm
  let Q : ℕ → ℝ → ℝ := fun n u => 1/2+c n u*t n+b n u*(t n)^2
  have hQ : Controlled I J Q := ((controlled_const (1/2)).add (hc.mul hT)).add (hb.mul (hT.pow 2))
  let Z : ℕ → ℝ → ℝ := fun n u =>
    R n u*vErr n u+rErr n u*Q n u+2*L n u*b n u+
    2*(L n u)^2*c n u+2*(L n u)^2*b n u*t n
  have hZ : Controlled I J Z := by
    exact ((((hRc.mul hv).add (hr.mul hQ)).add ((hL.const_mul 2).mul hb)).add
      (((hL.pow 2).const_mul 2).mul hc)).add ((((hL.pow 2).const_mul 2).mul hb).mul hT)
  refine ⟨Z,hZ,?_⟩
  intro n hn u hu
  dsimp [Z,Q]
  rw [hR n hn u hu,hV n hn u hu]
  ring

#print axioms Controlled.mul
#print axioms normalized_variance_scaled_residual
#print axioms unscaled_variance_scaled_residual
end ShellThirdLipschitzTransfer
