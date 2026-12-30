import AnalyticBounds.Upper
import AnalyticBounds.MainTerm

/-! Direct upper enclosure of the three-prime term in §11. -/
namespace SmoothQuadrature
open Real MeasureTheory intervalIntegral

theorem sigma_ceiling {v : ℝ} (hv : 133132 ≤ v) (hu : v ≤ 136827) :
    sigma v ≤ 0.0000175 := by
  have hl := endpoint_upper (x:=121132) (y:=2.312) (by norm_num)
    (by norm_num [oddSum,Finset.sum_range_succ])
  have hp : 0 < v - 12000 := by linarith
  have h := log_le_sub_one_of_pos (show 0 < (v-12000)/121132 by positivity)
  have he : log ((v-12000)/12000) =
      log ((v-12000)/121132) + log (121132/12000) := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1; ring
  rw [sigma_formula (by linarith) (by linarith)]
  unfold left right
  rw [max_eq_left (by linarith), min_eq_right (by linarith),
    harmonic_log (by norm_num) hp, div_le_iff₀ (by linarith : 0 < v)]
  linarith

theorem mass_ceiling {u : ℝ} (hu : 145132 ≤ u) (hu' : u ≤ 148827) :
    prefixMass u ≤ 2.16532 + 0.0000175 * (u-145132) := by
  have h₁ : (133132:ℝ) ≤ u-12000 := by linarith
  have h₂ := sigma_integrable (by norm_num) h₁ (by linarith)
  have h := integral_mono_on h₁ h₂ (_root_.intervalIntegrable_const (c := (0.0000175:ℝ)))
    (fun v hv => sigma_ceiling hv.1 (by linarith [hv.2]))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  unfold prefixMass
  rw [← integral_add_adjacent_intervals
    (sigma_integrable le_rfl (by norm_num : (24000:ℝ) ≤ 133132) (by norm_num)) h₂]
  linarith [cumulative_upper]

noncomputable def q₃ : ℝ := ∫ u in (145132:ℝ)..148827, tripleDensity u

theorem triple_mass_upper : q₃ ≤ 55248000 / 10^9 := by
  have hab : (145132:ℝ) ≤ 148827 := by norm_num
  have ht : IntervalIntegrable tripleDensity volume 145132 148827 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact triple_continuous
  have hh := harmonic_integrable (by norm_num) hab
  have hc := (_root_.intervalIntegrable_const (a:=145132) (b:=148827)
    (μ := volume) (c := (0.0000175:ℝ))).sub (hh.const_mul 0.37449)
  have hm := integral_mono_on hab ht hc (by
    intro v hv
    have hv' : 0 < v := by linarith [hv.1]
    rw [triple_identity hv.1 hv.2, div_le_iff₀ hv']
    refine (mass_ceiling hv.1 hv.2).trans ?_
    field_simp
    linarith)
  rw [intervalIntegral.integral_sub (_root_.intervalIntegrable_const) (hh.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hm
  have hl := (ratio_error (by norm_num : (0:ℝ) < 145132) hab 3).1
  norm_num [oddSum, Finset.sum_range_succ] at hl
  unfold harmonic at hl
  unfold q₃
  linarith

theorem composite_mass_upper : q₂ + q₃ ≤ 222969376 / 10^9 := by
  linarith [semiprime_bounds.2,triple_mass_upper]

end SmoothQuadrature
