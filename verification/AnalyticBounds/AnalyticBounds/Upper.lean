import AnalyticBounds.Cumulative

/-! An upper primitive for the two-prime cumulative integral, used
in the upper estimate on the harmonic mass of triples. -/
namespace SmoothQuadrature
open Real Finset MeasureTheory intervalIntegral

noncomputable def upperPrimitive (v : ℝ) :=
  log (v/12000)^2 / 2 + ∑ i ∈ range 8, (12000/v)^(i+1) / ((i:ℝ)+1)^2
noncomputable def upperDensity (v : ℝ) :=
  (log (v/12000) - ∑ i ∈ range 8, (12000/v)^(i+1) / ((i:ℝ)+1)) / v

theorem upper_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt upperPrimitive (upperDensity v) v := by
  have hl := ((hasDerivAt_id' v).div_const 12000).log (by positivity)
  have hs := HasDerivAt.sum (u := range 8) (fun i _ => power_deriv hv i)
  convert ((hl.pow 2).div_const 2).add hs using 1
  unfold upperDensity
  simp only [← Finset.sum_div, Finset.sum_neg_distrib, Nat.cast_ofNat]
  norm_num
  field_simp
  ring

theorem upper_comparison {v : ℝ} (hv : 24000 ≤ v) (hu : v ≤ 133132) :
    sigma v ≤ upperDensity v := by
  have hv' : 0 < v := by linarith
  have ht : |12000/v| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hv']
    linarith
  have he : log ((v-12000)/12000) = log (v/12000) + log (1-12000/v) := by
    rw [← Real.log_mul (by positivity) (sub_pos.mpr (lt_of_abs_lt ht)).ne']
    congr 1
    field_simp
    ring
  rw [sigma_formula hv (by linarith)]
  unfold left right upperDensity
  rw [max_eq_left (by linarith), min_eq_right (by linarith),
    harmonic_log (by norm_num) (by linarith), he]
  have ht' := hasSum_pow_div_log_of_abs_lt_one ht
  have h := sum_le_hasSum (range 8) (fun i _ => by positivity) ht'
  apply div_le_div_of_nonneg_right _ hv'.le
  linarith

theorem endpoint_upper {x y : ℝ} (hx : 96000 ≤ x)
    (hb : oddSum ((x-96000)/(x+96000)) 5 +
      2*((x-96000)/(x+96000))^11 * (1-((x-96000)/(x+96000))^2)⁻¹ +
      3*(69314718056/10^11) ≤ y) :
    log (x/12000) ≤ y := by
  have h := (ratio_error (by norm_num : (0:ℝ) < 96000) hx 5).2
  rw [harmonic_log (by norm_num) (by linarith)] at h
  have hx' : 0 < x := by linarith
  have he : log (x/12000) = log (2^3) + log (x/96000) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  rw [he, log_pow]
  push_cast
  norm_num at h
  have hh := log_two_cert.2
  norm_num at hh
  linarith

theorem cumulative_ceiling_value :
    upperPrimitive 133132 - upperPrimitive 24000 ≤ 2.16532 := by
  have h1 := endpoint_upper (x:=133132) (y:=2.406435) (by norm_num)
    (by norm_num [oddSum,Finset.sum_range_succ])
  have hp : 0 ≤ log ((133132:ℝ)/12000) := log_nonneg (by norm_num)
  have hlo := log_two_cert.1
  norm_num at hlo
  have ha := pow_le_pow_left₀ hp h1 2
  have hb := pow_le_pow_left₀ (by norm_num) hlo 2
  norm_num [upperPrimitive,Finset.sum_range_succ] at ha hb ⊢
  linarith

theorem cumulative_upper : (∫ v in (24000:ℝ)..133132, sigma v) ≤ 2.16532 := by
  have hab : (24000:ℝ) ≤ 133132 := by norm_num
  have hp (v : ℝ) (h : v ∈ Set.uIcc (24000:ℝ) 133132) : 0 < v := by
    rw [Set.uIcc_of_le hab] at h
    linarith [h.1]
  have hi : IntervalIntegrable upperDensity volume 24000 133132 := by
    apply ContinuousOn.intervalIntegrable
    have hh : ContinuousOn (fun v : ℝ => 12000/v) (Set.uIcc (24000:ℝ) 133132) :=
      continuousOn_const.div continuousOn_id (fun v h => (hp v h).ne')
    have hl : ContinuousOn (fun v : ℝ => log (v/12000)) (Set.uIcc (24000:ℝ) 133132) :=
      (continuous_id.div_const _).continuousOn.log (fun v h => (div_pos (hp v h) (by norm_num)).ne')
    have ht : Continuous (fun t : ℝ => ∑ i ∈ range 8, t^(i+1)/((i:ℝ)+1)) := by fun_prop
    exact (hl.sub (ht.comp_continuousOn hh)).div continuousOn_id (fun v h => (hp v h).ne')
  refine le_trans ?_ cumulative_ceiling_value
  rw [← integral_eq_sub_of_hasDerivAt (fun v h => upper_deriv (hp v h)) hi]
  exact integral_mono_on hab (sigma_integrable le_rfl hab (by norm_num)) hi
    fun v h => upper_comparison h.1 h.2

end SmoothQuadrature
