/- SPDX-License-Identifier: MIT -/
import ConvexGeometryCore
import IsometryTransportCore
import ConvexHausdorffAbsolute
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ConvexDistancePolarSharp
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def capTruncation (e : E) (h : ℝ) : Set E :=
  closedBall (0:E) 1 ∩ {x : E | |⟪e,x⟫_ℝ|≤1-h}

/-- The cap-shaved body after positive volume normalization. The small-cap
hypothesis is separated from the cap-volume bound. -/
theorem capTruncation_equal_volume_annulus (e : E) (he : ‖e‖=1)
    (hd : 0<Module.finrank ℝ E) (h : ℝ) (hh : 0<h) (hh1 : h≤1/2)
    (hsmall : (volume : Measure E).real (closedBall (0:E) 1\capTruncation e h)/
      (volume : Measure E).real (closedBall (0:E) 1)≤h/4) :
    let B := closedBall (0:E) 1
    let ε := (volume : Measure E).real (B\capTruncation e h)/(volume : Measure E).real B
    ∃ K : Set E, IsClosed K ∧ Convex ℝ K ∧
      (volume : Measure E) K = (volume : Measure E) B ∧
      (∫ x : E, x ∂normalizedVolume K)=0 ∧
      closedBall (0:E) (1-h)⊆K ∧ K⊆closedBall (0:E) (1+h/2) ∧
      (volume : Measure E).real (B\K)/(volume : Measure E).real B≤ε ∧
      h/2≤Metric.hausdorffDist K B ∧ Metric.hausdorffDist K B≤h := by
  dsimp only
  let B := closedBall (0:E) 1
  let C := capTruncation e h
  let μ := (volume : Measure E)
  let V := μ.real B
  let ε := μ.real (B\C)/V
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hBpos : μ B≠0 := (measure_closedBall_pos μ (0:E) zero_lt_one).ne'
  have hV : 0<V := ENNReal.toReal_pos hBpos hBfin
  have hε0 : 0≤ε := div_nonneg measureReal_nonneg hV.le
  have hεsmall : ε≤h/4 := hsmall
  have hεhalf : ε≤1/2 := by linarith
  have h1ε : 0<1-ε := by linarith
  have hClose : IsClosed C := isClosed_closedBall.inter (isClosed_le (by fun_prop) continuous_const)
  have hCsub : C⊆B := inter_subset_left
  have hCfin : μ C≠∞ := measure_ne_top_of_subset hCsub hBfin
  have hCconv : Convex ℝ C := by
    apply (convex_closedBall (0:E) 1).inter
    intro x hx y hy a b ha hb hab
    change |⟪e,x⟫_ℝ|≤1-h at hx
    change |⟪e,y⟫_ℝ|≤1-h at hy
    change |⟪e,a • x+b • y⟫_ℝ|≤1-h
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    calc
      _≤|a*⟪e,x⟫_ℝ|+|b*⟪e,y⟫_ℝ|:=abs_add_le _ _
      _≤a*(1-h)+b*(1-h):=by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]; gcongr
      _=1-h:=by rw [←add_mul,hab,one_mul]
  have hCin : closedBall (0:E) (1-h)⊆C := by
    intro x hx
    have hn : ‖x‖≤1-h := by simpa only [mem_closedBall,dist_zero_right] using hx
    refine ⟨closedBall_subset_closedBall (by linarith : 1-h≤1) hx,?_⟩
    change |⟪e,x⟫_ℝ|≤1-h
    exact (abs_real_inner_le_norm e x).trans (by rw [he,one_mul]; exact hn)
  have hC0 : (0:E)∈C := hCin (mem_closedBall_self (by linarith))
  have hCvol : μ.real C=(1-ε)*V := by
    have hs := measureReal_sdiff (μ:=μ) hCsub hClose.measurableSet hBfin
    change μ.real (B\C)=V-μ.real C at hs
    have heq : ε*V=V-μ.real C := by unfold ε; rw [div_mul_cancel₀ _ hV.ne',hs]
    nlinarith only [heq]
  have hCpos : μ C≠0 := by
    intro hn
    have hm : μ.real C=0 := by rw [Measure.real,hn,ENNReal.toReal_zero]
    rw [hCvol] at hm
    exact (mul_pos h1ε hV).ne' hm
  let d : ℝ := Module.finrank ℝ E
  have hd1 : 1≤d := by
    change 1≤(Module.finrank ℝ E:ℝ)
    exact_mod_cast (show 1≤Module.finrank ℝ E by omega)
  have hd0 : 0<d := by linarith
  let scl := ((1-ε)⁻¹)^(1/d)
  have hscl : 0<scl := Real.rpow_pos_of_pos (inv_pos.mpr h1ε) _
  have hbase : 1≤(1-ε)⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ h1ε).mpr (by linarith)
  have hscl1 : 1≤scl := Real.one_le_rpow hbase (by positivity)
  have hscld : scl^Module.finrank ℝ E=(1-ε)⁻¹ := by
    unfold scl
    rw [←Real.rpow_mul_natCast (inv_nonneg.mpr h1ε.le)]
    change ((1-ε)⁻¹)^((1/d)*d)=_
    rw [div_mul_cancel₀ _ hd0.ne',Real.rpow_one]
  have hsclclose : scl≤1+h/2 := by
    have hsclbase : scl≤(1-ε)⁻¹ := Real.rpow_le_self_of_one_le hbase (by
      apply (div_le_one hd0).mpr hd1)
    have hInv : (1-ε)⁻¹≤1+2*ε := by
      rw [inv_eq_one_div]
      apply (div_le_iff₀ h1ε).mpr
      have hp := mul_nonneg hε0 (show 0≤1-2*ε by linarith)
      nlinarith only [hp]
    exact hsclbase.trans (hInv.trans (by linarith))
  let K := (fun x : E => scl⁻¹ • x) ⁻¹' C
  have hKclose : IsClosed K := hClose.preimage (continuous_const.smul continuous_id)
  have hKcv : Convex ℝ K := hCconv.smul_preimage scl⁻¹
  have hCtoK : C⊆K := by
    intro x hx
    change scl⁻¹ • x∈C
    have hi0 : 0≤scl⁻¹ := inv_nonneg.mpr hscl.le
    have hi1 : scl⁻¹≤1 := by rw [inv_eq_one_div]; exact (div_le_one hscl).mpr hscl1
    have hc := hCconv hx hC0 hi0 (sub_nonneg.mpr hi1) (show scl⁻¹+(1-scl⁻¹)=1 by ring)
    simpa only [smul_zero,add_zero] using hc
  have hKin : closedBall (0:E) (1-h)⊆K := hCin.trans hCtoK
  have hKout : K⊆closedBall (0:E) (1+h/2) := by
    intro x hx
    have hxC : scl⁻¹ • x∈C := hx
    have hn : ‖scl⁻¹ • x‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hxC.1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hscl.le),inv_mul_eq_div] at hn
    exact mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact ((div_le_one hscl).mp hn).trans hsclclose)
  have hvolK : μ K=μ B := by
    have hraw := volume_affinity_preimage C hClose.measurableSet (0:E) scl⁻¹ (inv_pos.mpr hscl)
    simp only [zero_add,inv_pow,inv_inv] at hraw
    change μ K = ENNReal.ofReal (scl^Module.finrank ℝ E)*μ C at hraw
    have hKfin : μ K≠∞ := hraw.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCfin)
    apply (ENNReal.toReal_eq_toReal_iff' hKfin hBfin).mp
    rw [hraw,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hscl.le _),hscld]
    change (1-ε)⁻¹*μ.real C=V
    rw [hCvol,←mul_assoc,inv_mul_cancel₀ h1ε.ne',one_mul]
  have hKsymm (x : E) : -x∈K↔x∈K := by
    change scl⁻¹ • (-x)∈C ↔ scl⁻¹ • x∈C
    simp only [C,capTruncation,mem_inter_iff,mem_ofPred_eq,smul_neg,mem_closedBall,dist_zero_right,norm_neg,inner_neg_right,abs_neg]
  have hCenter : (∫ x : E,x ∂normalizedVolume K)=0 := by
    let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have hp : L ⁻¹' K=K := by ext x; exact hKsymm x
    have hm := normalizedVolume_map_isometry L K hKclose.measurableSet
    rw [hp] at hm
    have hI : (∫ x : E,x ∂normalizedVolume K)=-(∫ x : E,x ∂normalizedVolume K) := calc
      _=∫ x : E,x ∂((normalizedVolume K).map L):=by rw [hm]
      _=∫ x : E,-x ∂normalizedVolume K:=integral_map L.continuous.measurable.aemeasurable (by fun_prop)
      _=_:=integral_neg (fun x : E => x)
    have heq : (2:ℝ) • (∫ x : E,x ∂normalizedVolume K)=0 := by
      rw [two_smul]
      nth_rewrite 1 [hI]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp heq).resolve_left (by norm_num)
  have hmissing : μ.real (B\K)/V≤ε :=
    div_le_div_of_nonneg_right (measureReal_mono (sdiff_subset_sdiff_right hCtoK)
      (measure_ne_top_of_subset sdiff_subset hBfin)) hV.le
  have hKne : K.Nonempty := ⟨0,hKin (mem_closedBall_self (by linarith))⟩
  have hBne : B.Nonempty := ⟨0,mem_closedBall_self zero_le_one⟩
  have hKbounded : Bornology.IsBounded K := isBounded_closedBall.subset hKout
  have hHfin : hausdorffEDist B K≠⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hBne hKne isBounded_closedBall hKbounded
  have hLower : h/2≤Metric.hausdorffDist K B := by
    have hInf : h/2≤Metric.infDist e K := (Metric.le_infDist hKne).mpr (by
      intro x hx
      have hxC : scl⁻¹ • x∈C := hx
      have hp : |⟪e,scl⁻¹ • x⟫_ℝ|≤1-h := hxC.2
      rw [real_inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr hscl.le),inv_mul_eq_div] at hp
      have hxI : ⟪e,x⟫_ℝ≤scl*(1-h) := (le_abs_self _).trans (by
        have q := (div_le_iff₀ hscl).mp hp
        simpa only [mul_comm] using q)
      have hxx : ⟪e,x⟫_ℝ≤1-h/2 := by
        refine hxI.trans ?_
        have ha := mul_le_mul_of_nonneg_right hsclclose (by linarith : 0≤1-h)
        nlinarith only [ha,sq_nonneg h]
      have hs := real_inner_le_norm e (e-x)
      rw [inner_sub_right,real_inner_self_eq_norm_sq,he,one_mul] at hs
      rw [dist_eq_norm]
      nlinarith only [hs,hxx])
    have hEB : e∈B := by simpa only [B,mem_closedBall,dist_zero_right,he] using (le_rfl : (1:ℝ)≤1)
    have hD := Metric.infDist_le_hausdorffDist_of_mem hEB hHfin
    rw [Metric.hausdorffDist_comm] at hD
    exact hInf.trans hD
  have hUpper : Metric.hausdorffDist K B≤h :=
    hausdorff_le_of_ball_sandwich K (0:E) 1 h zero_lt_one hh.le (by linarith)
      hKin (hKout.trans (closedBall_subset_closedBall (by linarith)))
  exact ⟨K,hKclose,hKcv,hvolK,hCenter,hKin,hKout,hmissing,hLower,hUpper⟩
#print axioms capTruncation_equal_volume_annulus
end ConvexDistancePolarSharp
