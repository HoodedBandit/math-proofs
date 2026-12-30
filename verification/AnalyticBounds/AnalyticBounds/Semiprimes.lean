import AnalyticBounds.Sigma
import AnalyticBounds.Evaluation

/-! The continuous semiprime mass q₂ in §11. The two integrals meet
at 137700 ticks, the exact point where the two cutoffs switch. -/
namespace SmoothQuadrature
open Real MeasureTheory intervalIntegral

noncomputable def q₂ : ℝ := ∫ v in (136932:ℝ)..148827, sigma v
noncomputable def weighted (v : ℝ) := cubic v * v * sigma v

theorem sigma_nonneg {v : ℝ} (hv : 24000 ≤ v) (hu : v ≤ 148827) : 0 ≤ sigma v := by
  obtain ⟨hl,hle,_,_⟩ := endpoints hv hu
  rw [sigma_formula hv hu, harmonic_log hl (hl.trans_le hle)]
  exact div_nonneg (log_nonneg ((one_le_div hl).mpr hle)) (by linarith)

theorem weighted_integrable {a b : ℝ} (ha : 24000 ≤ a) (hab : a ≤ b) (hb : b ≤ 148827) :
    IntervalIntegrable weighted volume a b := by
  apply (sigma_integrable ha hab hb).continuousOn_mul (g := fun v => cubic v * v)
  unfold cubic
  fun_prop

theorem weighted_eq :
    (∫ v in (136932:ℝ)..148827, weighted v) = weightedMass := by
  have he {v : ℝ} (hv : 136932 ≤ v) (hu : v ≤ 148827) :
      weighted v = cubic v * log (right v / left v) := by
    obtain ⟨hl,hle,_,_⟩ := endpoints (by linarith : 24000 ≤ v) hu
    have hp : 0 < v := by linarith
    unfold weighted
    rw [sigma_formula (by linarith) hu, harmonic_log hl (hl.trans_le hle)]
    field_simp
    ring
  have ha : (∫ v in (136932:ℝ)..137700, weighted v) =
      antideriv 12000 137700 - antideriv 12000 136932 := by
    rw [← cubic_integral (by norm_num) (by norm_num) (by norm_num)]
    apply intervalIntegral.integral_congr
    intro v h
    rw [Set.uIcc_of_le (by norm_num : (136932:ℝ) ≤ 137700)] at h
    rw [he h.1 (by linarith [h.2])]
    unfold left right
    rw [min_eq_right (by linarith [h.2]),max_eq_left (by linarith [h.2])]
  have hb : (∫ v in (137700:ℝ)..148827, weighted v) =
      -(antideriv 125700 148827 - antideriv 125700 137700) := by
    rw [← cubic_integral (by norm_num) (by norm_num) (by norm_num),
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro v h
    rw [Set.uIcc_of_le (by norm_num : (137700:ℝ) ≤ 148827)] at h
    rw [he (by linarith [h.1]) h.2]
    unfold left right
    dsimp only
    rw [min_eq_left (by linarith [h.1]),max_eq_right (by linarith [h.1]),
      ← mul_neg, ← log_inv, inv_div]
  rw [← integral_add_adjacent_intervals (b := (137700:ℝ))
    (weighted_integrable (by norm_num) (by norm_num) (by norm_num))
    (weighted_integrable (by norm_num) (by norm_num) (by norm_num)), ha, hb]
  rfl

theorem weighted_comparison : 0.999996 * q₂ ≤ weightedMass ∧ weightedMass ≤ q₂ := by
  have hb : (136932 : ℝ) ≤ 148827 := by norm_num
  have hs := sigma_integrable (by norm_num) hb (by norm_num)
  have hw := weighted_integrable (by norm_num) hb (by norm_num)
  unfold q₂
  rw [← weighted_eq, ← intervalIntegral.integral_const_mul]
  constructor
  · apply integral_mono_on hb (hs.const_mul _) hw
    intro v h
    exact mul_le_mul_of_nonneg_right (cubic_bound h.1 h.2).1
      (sigma_nonneg (by linarith [h.1]) h.2)
  · apply integral_mono_on hb hw hs
    intro v h
    exact mul_le_of_le_one_left (sigma_nonneg (by linarith [h.1]) h.2) (cubic_bound h.1 h.2).2

/-- This is stronger than the table's upper enclosure of 167723720 billionths. -/
theorem semiprime_bounds : 167720703 / 10^9 ≤ q₂ ∧ q₂ ≤ 167721376 / 10^9 := by
  constructor <;> linarith [weighted_comparison, weighted_bound]

end SmoothQuadrature
