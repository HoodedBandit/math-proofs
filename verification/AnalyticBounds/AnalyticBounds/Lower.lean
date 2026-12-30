import AnalyticBounds.Cumulative

/-! A uniform lower polynomial for the triple part of the normalized gain. -/
namespace SmoothQuadrature
open Real Finset MeasureTheory intervalIntegral

theorem sigma_floor {v : ℝ} (hv : 133132 ≤ v) (hu : v ≤ 136827) :
    0.0000168 ≤ sigma v := by
  have hh := log_endpoint_lower (x := 121132) (by norm_num)
  have h2 := log_two_cert
  norm_num [oddSum,Finset.sum_range_succ] at hh h2
  have hl : 2.31 ≤ log (121132/12000) := by norm_num; linarith
  have h := hl.trans (log_le_log (by norm_num)
    (show (121132:ℝ)/12000 ≤ (v-12000)/12000 by linarith))
  rw [sigma_formula (by linarith) (by linarith)]
  unfold left right
  rw [max_eq_left (by linarith), min_eq_right (by linarith),
    harmonic_log (by norm_num) (by linarith), le_div_iff₀ (by linarith : 0 < v)]
  linarith

theorem mass_floor {u : ℝ} (hu : 145132 ≤ u) (hu' : u ≤ 148827) :
    2.1648 + 0.0000168 * (u-145132) ≤ ∫ v in (24000:ℝ)..u-12000, sigma v := by
  have h₁ : (133132:ℝ) ≤ u-12000 := by linarith
  have h₂ := sigma_integrable (by norm_num) h₁ (by linarith)
  have h := integral_mono_on h₁ (_root_.intervalIntegrable_const (c := (0.0000168:ℝ))) h₂
    (fun v hv => sigma_floor hv.1 (by linarith [hv.2]))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [← integral_add_adjacent_intervals
    (sigma_integrable le_rfl (by norm_num : (24000:ℝ) ≤ 133132) (by norm_num)) h₂]
  linarith [cumulative_lower]

theorem fraction_floor {u : ℝ} (hu : 145132 ≤ u) (hu' : u ≤ 148827) :
    0.2983 + 0.00000471 * (u-145132) ≤ (u-101836)/u := by
  rw [le_div_iff₀ (by linarith : 0 < u)]
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')]

noncomputable def gainFloor (u : ℝ) :=
  (0.2983 + 0.00000471 * (u-145132)) * (2.1648 + 0.0000168 * (u-145132))

noncomputable def floorPrimitive (u : ℝ) :=
  0.2983 * 2.1648 * (u-145132) +
  (0.2983 * 0.0000168 + 0.00000471 * 2.1648) * (u-145132)^2 / 2 +
  (0.00000471 * 0.0000168) * (u-145132)^3 / 3

theorem floor_deriv (u : ℝ) : HasDerivAt floorPrimitive (gainFloor u) u := by
  have hd := (hasDerivAt_id' u).sub_const 145132
  have h := hd.const_mul (0.2983 * 2.1648)
  have h₂ := ((hd.pow 2).const_mul (0.2983 * 0.0000168 + 0.00000471 * 2.1648)).div_const 2
  have h₃ := ((hd.pow 3).const_mul (0.00000471 * 0.0000168)).div_const 3
  convert (h.add h₂).add h₃ using 1
  unfold gainFloor
  norm_num
  ring

theorem floor_integral :
    2491000/10^9 ≤ (∫ u in (145132:ℝ)..148827, gainFloor u) / 10^6 := by
  have hc : Continuous gainFloor := by unfold gainFloor; fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun v _ => floor_deriv v) (hc.intervalIntegrable _ _)]
  norm_num [floorPrimitive]

end SmoothQuadrature
