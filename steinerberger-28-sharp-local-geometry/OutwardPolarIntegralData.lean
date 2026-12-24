/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option warningAsError true
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Interval

namespace OutwardTopGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact polar-coordinate formula on a closed Haar ball for arbitrary
integrable (not necessarily radial) real functions. The angular measure is
Mathlib's actual Measure.toSphere Haar-induced measure. -/
theorem setIntegral_closedBall_polar_data (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E→ℝ) {T:ℝ} (hT : 0≤T)
    (hf : IntegrableOn f (closedBall (0:E) T) μ) :
    Integrable (fun θ : sphere (0:E) 1 =>
        ∫ t : ℝ in (0:ℝ)..T, t^(Module.finrank ℝ E-1)*f (t•(θ:E))) μ.toSphere ∧
    (∫ x in closedBall (0:E) T, f x ∂μ) =
      ∫ θ : sphere (0:E) 1,
        (∫ t : ℝ in (0:ℝ)..T, t^(Module.finrank ℝ E-1)*f (t•(θ:E))) ∂μ.toSphere := by
  let B := closedBall (0:E) T
  let g := B.indicator f
  let P := homeomorphUnitSphereProd E
  let k := Module.finrank ℝ E-1
  let ν := Measure.volumeIoiPow k
  let Q : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ := fun p => g ((p.2:ℝ) • (p.1:E))
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hg : Integrable g μ := (integrable_indicator_iff hB).2 hf
  have hsub : Integrable (fun x : ({0}ᶜ:Set E) => g x) (μ.comap Subtype.val) := by
    have hh : IntegrableOn g ({0}ᶜ:Set E) μ := hg.integrableOn
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hh
  have hcomp (x:({0}ᶜ:Set E)) : Q (P x)=g x := by
    have h := congrArg Subtype.val (P.symm_apply_apply x)
    change (↑(P x).2 : ℝ) • (↑(P x).1:E) = (x:E) at h
    unfold Q
    rw [h]
  have hPres : MeasurePreserving P (μ.comap Subtype.val) (μ.toSphere.prod ν) :=
    μ.measurePreserving_homeomorphUnitSphereProd
  have hQ : Integrable Q (μ.toSphere.prod ν) :=
    (hPres.integrable_comp_emb P.measurableEmbedding).mp
      (hsub.congr (ae_of_all _ fun x => (hcomp x).symm))
  have hRad (θ:sphere (0:E) 1) :
      (∫ r:Ioi (0:ℝ), Q (θ,r) ∂ν) =
      ∫ t : ℝ in (0:ℝ)..T, t^k*f (t•(θ:E)) := by
    unfold ν Measure.volumeIoiPow Q
    simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul]
    change (∫ r:Ioi (0:ℝ), Real.toNNReal ((r:ℝ)^k) • g ((r:ℝ)•(θ:E)) ∂(volume.comap Subtype.val)) = _
    rw [integral_subtype_comap measurableSet_Ioi (fun a:ℝ => Real.toNNReal (a^k) • g (a•(θ:E)))]
    have hEq (t:ℝ) (ht:t∈Ioi 0) :
        Real.toNNReal (t^k) • g (t•(θ:E)) =
          (Ioc (0:ℝ) T).indicator (fun t => t^k*f (t•(θ:E))) t := by
      have ht' : 0<t := ht
      have hθ : ‖(θ:E)‖=1 := mem_sphere_zero_iff_norm.mp θ.property
      have hn : ‖t•(θ:E)‖=t := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht',hθ,mul_one]
      rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg ht'.le _),smul_eq_mul]
      by_cases h : t≤T
      · have hb : t•(θ:E)∈B := by
          rw [mem_closedBall,dist_zero_right,hn]
          exact h
        rw [show g (t•(θ:E))=f (t•(θ:E)) from indicator_of_mem hb _,
          indicator_of_mem (show t∈Ioc (0:ℝ) T from ⟨ht',h⟩)]
      · have hb : t•(θ:E)∉B := by
          rw [mem_closedBall,dist_zero_right,hn]
          exact h
        rw [show g (t•(θ:E))=0 from indicator_of_notMem hb _,
          mul_zero,indicator_of_notMem (show t∉Ioc (0:ℝ) T from fun ht => h ht.2)]
    rw [setIntegral_congr_fun measurableSet_Ioi hEq,integral_indicator measurableSet_Ioc]
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (0:ℝ) T⊆ Ioi 0 from fun _ hx=>hx.1),
      ← intervalIntegral.integral_of_le hT]
    exact (measurable_subtype_coe.pow_const _).real_toNNReal
  constructor
  · exact hQ.integral_prod_left.congr (ae_of_all _ hRad)
  change (∫ x in B, f x ∂μ)=_
  rw [←integral_indicator hB]
  change (∫ x:E, g x ∂μ)=_
  calc
    _ = ∫ x:({0}ᶜ:Set E), g x ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _ = ∫ p, Q p ∂μ.toSphere.prod ν := by
      simpa only [hcomp] using hPres.integral_comp P.measurableEmbedding Q
    _ = _ := by
      rw [integral_prod _ hQ]
      simp_rw [hRad]
      rfl

end OutwardTopGraph
#print axioms OutwardTopGraph.setIntegral_closedBall_polar_data
