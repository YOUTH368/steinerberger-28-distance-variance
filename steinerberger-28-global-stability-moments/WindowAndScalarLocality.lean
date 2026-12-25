import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

section
noncomputable section
/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
open MeasureTheory Set
open scoped ENNReal symmDiff
namespace QuantitativeBathtub

/-- Exact symmetric-difference mass of two unit-mass sets whose
intersection has the length of overlapping unit intervals. -/
theorem window_mass_parameter {X : Type*} [MeasurableSpace X]
    (ω : Measure X) (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS1 : ω S = 1) (hT1 : ω T = 1)
    (u v : ℝ) (hinter : ω (S ∩ T) = ENNReal.ofReal (1-|u-v|)) :
    (ω (S ∆ T)).toReal = 2*min |u-v| 1 := by
  have hfin : ω (S ∩ T) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [hS1]) (measure_mono inter_subset_left)
  have hd : Disjoint (S \ T) (T \ S) := by
    rw [Set.disjoint_left]
    exact fun _ hx hy=>hx.2 hy.1
  have hST : S \ T = S \ (S ∩ T) := by ext x; simp
  have hTS : T \ S = T \ (S ∩ T) := by ext x; simp
  rw [Set.symmDiff_def,measure_union hd (hT.diff hS),hST,hTS,
    measure_sdiff inter_subset_left (hS.inter hT).nullMeasurableSet hfin,
    measure_sdiff inter_subset_right (hS.inter hT).nullMeasurableSet hfin,hS1,hT1]
  have hnon : 1-ω (S ∩ T) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [ENNReal.toReal_add hnon hnon,hinter]
  by_cases hsmall : |u-v|≤1
  · have hh : 0≤1-|u-v| := sub_nonneg.mpr hsmall
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ hh,
      ENNReal.toReal_ofReal (by linarith [abs_nonneg (u-v)]),min_eq_left hsmall]
    ring_nf
  · have hlarge : 1≤|u-v| := le_of_not_ge hsmall
    rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hlarge),tsub_zero,
      ENNReal.toReal_one,min_eq_right hlarge]
    norm_num

/-- The exact unit-window mass formula makes small mass difference imply
small parameter difference, even before a local quadratic lower bound. -/
theorem window_mass_small_parameter {u v m : ℝ}
    (h : m=2*min |u-v| 1) (hm : m<2) :
    |u-v|=m/2 := by
  have hh : |u-v|<1 := by
    by_contra! hlarge
    rw [min_eq_right hlarge] at h
    linarith
  rw [min_eq_left hh.le] at h
  linarith
#print axioms window_mass_parameter
#print axioms window_mass_small_parameter
end QuantitativeBathtub
end
end

section
noncomputable section
/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
open Filter Set
open scoped Topology
namespace QuantitativeBathtub

/-- Differentiability at a single point suffices for a bounded local secant
slope, the only regularity needed in the mean-envelope argument. -/
theorem local_deriv_difference_bound {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) :
    ∃ L : ℝ, 0<L ∧ ∀ᶠ x : ℝ in 𝓝[≠] 0, |f (a+x)-f a|≤L*|x| := by
  let L := |d|+1
  have hL : 0<L := by dsimp [L]; linarith [abs_nonneg d]
  refine ⟨L,hL,?_⟩
  have ht := (continuous_abs.continuousAt (x:=d)).tendsto.comp h.tendsto_slope_zero
  have hlt : |d|<L := by dsimp [L]; linarith
  have he := ht.eventually_lt_const hlt
  filter_upwards [he,self_mem_nhdsWithin] with x hx hn
  have hn' : x≠0 := hn
  have hp : 0 < |x| := abs_pos.mpr hn'
  change |x⁻¹ • (f (a+x)-f a)|<L at hx
  rw [smul_eq_mul,abs_mul,abs_inv,mul_comm,← div_eq_mul_inv] at hx
  exact ((div_lt_iff₀ hp).mp hx).le

/-- Locality of low sublevels follows from the subsequential concentration
property: no uniform compact interval or differentiability of V assumed. -/
theorem parameter_locality_of_subseq {V : ℝ → ℝ} {u : ℝ}
    (hmin : ∀ v : ℝ, 0≤v → V u≤V v)
    (hseq : ∀ w : ℕ → ℝ, (∀ n, 0≤w n) →
      Tendsto (fun n=>V (w n)) atTop (𝓝 (V u)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 u)) :
    ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ v : ℝ, 0≤v → V v<V u+δ → |v-u|<ε := by
  intro ε hε
  by_contra! h
  have hδ (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity
  choose w hw0 hwV hwFar using (fun n : ℕ => h (1/((n:ℝ)+1)) (hδ n))
  have htop : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hupper : Tendsto (fun n : ℕ => V u+1/((n:ℝ)+1)) atTop (𝓝 (V u)) := by
    simpa using (tendsto_const_nhds (x:=V u)).add htop
  have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n=>hmin (w n) (hw0 n)) (fun n=>(hwV n).le)
  obtain ⟨φ,hφ,hnear⟩ := hseq w hw0 hlim
  have hd : Tendsto (fun n : ℕ => w (φ n)-u) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hnear.sub (tendsto_const_nhds (x:=u))
  have hdist : Tendsto (fun n : ℕ => |w (φ n)-u|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.comp hd
  have he := hdist.eventually_lt_const hε
  obtain ⟨n,hn⟩ := he.exists
  exact not_lt_of_ge (hwFar (φ n)) hn

#print axioms local_deriv_difference_bound
#print axioms parameter_locality_of_subseq
end QuantitativeBathtub
end
end

