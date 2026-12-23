/- SPDX-License-Identifier: MIT -/
import CapShavingSharpnessWitness
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolarSharp
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- No strictly smaller Hausdorff power than d+3 can be a positive uniform
lower bound for the squared variance gap, even at arbitrarily small
positive Hausdorff displacement and arbitrarily small squared variance gap. -/
theorem cap_shaving_no_smaller_power (hd : 2≤Module.finrank ℝ E)
    (e : E) (he : ‖e‖=1) (p c η : ℝ)
    (hp : 0<p) (hpD : p<(Module.finrank ℝ E:ℝ)+3)
    (hc : 0<c) (hη : 0<η) :
    let B := closedBall (0:E) 1
    ∃ K : Set E, IsClosed K ∧ Convex ℝ K ∧
      (volume : Measure E) K=(volume : Measure E) B ∧
      (∫ x : E,x ∂normalizedVolume K)=0 ∧
      0<Metric.hausdorffDist K B ∧ Metric.hausdorffDist K B<η ∧
      (pairDistanceVariance (normalizedVolume K)-pairDistanceVariance (normalizedVolume B))^2<η ∧
      (pairDistanceVariance (normalizedVolume K)-pairDistanceVariance (normalizedVolume B))^2<
        c*(Metric.hausdorffDist K B)^p := by
  dsimp only
  let B := closedBall (0:E) 1
  let n := Module.finrank ℝ E
  let D : ℝ := n+3
  let C : ℝ := 12544*8^(n-1)
  let q := D-p
  have hC : 0<C := by unfold C; positivity
  have hD : 0<D := by unfold D; positivity
  have hq : 0<q := by unfold q D n; linarith
  let a := (c/((2:ℝ)^p*C))^(1/q)
  let b := (η/C)^(1/D)
  have ha : 0<a := Real.rpow_pos_of_pos (div_pos hc (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC)) _
  have hb : 0<b := Real.rpow_pos_of_pos (div_pos hη hC) _
  have hap : a^q=c/((2:ℝ)^p*C) := by
    unfold a
    rw [←Real.rpow_mul (div_nonneg hc.le (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC.le)),
      div_mul_cancel₀ _ hq.ne',Real.rpow_one]
  have hbp : b^D=η/C := by
    unfold b
    rw [←Real.rpow_mul (div_nonneg hη.le hC.le),div_mul_cancel₀ _ hD.ne',Real.rpow_one]
  let z : ℝ := 1/(64*8^(n-1))
  have hz : 0<z := by unfold z; positivity
  let h := min (min (a/2) (b/2)) (min (η/2) z)
  have hh : 0<h := by unfold h; positivity
  have hha : h<a := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hhb : h<b := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hhη : h<η := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hhsmall : h≤z := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K,hK,hcv,hV,hcK,hLo,hHi,hVar⟩ := cap_shaving_variance_sharpness_witness hd e he h hh hhsmall
  let H := Metric.hausdorffDist K B
  let G := pairDistanceVariance (normalizedVolume K)-pairDistanceVariance (normalizedVolume B)
  have hH : 0<H := lt_of_lt_of_le (by positivity : 0<h/2) hLo
  have hVar' : G^2≤C*h^D := by
    change G^2≤C*h^(n+3) at hVar
    change G^2≤C*h^((n:ℝ)+3)
    rw [show (n:ℝ)+3=((n+3:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
    exact hVar
  have hTiny : G^2<η := by
    have ht := Real.rpow_lt_rpow hh.le hhb hD
    rw [hbp] at ht
    exact hVar'.trans_lt (by
      have hm := mul_lt_mul_of_pos_left ht hC
      exact hm.trans_eq (by field_simp [hC.ne']))
  have hSharp : G^2<c*H^p := by
    have hqbound := Real.rpow_lt_rpow hh.le hha hq
    rw [hap] at hqbound
    have h2p : 0<(2:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
    have hcp : C*h^q < c/(2:ℝ)^p := by
      have hm := mul_lt_mul_of_pos_left hqbound hC
      refine hm.trans_eq ?_
      field_simp [hC.ne',h2p.ne']
    have hhp : 0<h^p := Real.rpow_pos_of_pos hh _
    calc
      _≤C*h^D:=hVar'
      _=(C*h^q)*h^p:=by
        have heq : h^D=h^q*h^p := by
          rw [←Real.rpow_add hh,show q+p=D by dsimp [q]; ring]
        calc
          _=C*(h^q*h^p):=congrArg (fun x : ℝ => C*x) heq
          _=_:=by ring
      _ < (c/(2:ℝ)^p)*h^p:=mul_lt_mul_of_pos_right hcp hhp
      _ = c*(h/2)^p := by rw [Real.div_rpow hh.le (by norm_num : (0:ℝ)≤2)]; ring
      _≤c*H^p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hLo hp.le) hc.le
  exact ⟨K,hK,hcv,hV,hcK,hH,hHi.trans_lt hhη,hTiny,hSharp⟩
#print axioms cap_shaving_no_smaller_power
end ConvexDistancePolarSharp
