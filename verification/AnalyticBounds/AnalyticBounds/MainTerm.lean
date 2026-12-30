import AnalyticBounds.Triples
import AnalyticBounds.Lower
import AnalyticBounds.Gain

/-! A direct integral certificate for the lower bound on A in (7).
The independent variable in the multiple-prime terms is in ticks.
This evaluates the limiting integrals, without presupposing that counts
of integers are distributed according to those integrals. -/
namespace SmoothQuadrature
open MeasureTheory intervalIntegral

noncomputable def tripleGain :=
  (∫ u in (145132:ℝ)..148827, (u-101836) * tripleDensity u) / 10^6

noncomputable def mainGain := primeGain + semiprimeGain + tripleGain

theorem triple_continuous :
    ContinuousOn tripleDensity (Set.Icc 145132 148827) := by
  have hp := continuousOn_primitive_interval'
    (sigma_integrable le_rfl (by norm_num : (24000:ℝ) ≤ 136827) (by norm_num))
    Set.left_mem_uIcc
  rw [Set.uIcc_of_le (by norm_num : (24000:ℝ) ≤ 136827)] at hp
  have hc : ContinuousOn prefixMass (Set.Icc 145132 148827) := by
    refine hp.comp (continuous_id.sub continuous_const).continuousOn ?_
    intro u h
    change u-12000 ∈ Set.Icc (24000:ℝ) 136827
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hn (u : ℝ) (h : u ∈ Set.Icc (145132:ℝ) 148827) : u ≠ 0 := by linarith [h.1]
  exact (hc.div continuousOn_id hn).congr (fun _ h => triple_identity h.1 h.2)

theorem triple_gain_lower : 2491000 / 10^9 ≤ tripleGain := by
  have hab : (145132:ℝ) ≤ 148827 := by norm_num
  have hc : Continuous gainFloor := by unfold gainFloor; fun_prop
  have hi : IntervalIntegrable (fun u => (u-101836) * tripleDensity u) volume 145132 148827 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_id.sub continuousOn_const).mul triple_continuous
  refine floor_integral.trans (div_le_div_of_nonneg_right
    (integral_mono_on hab (hc.intervalIntegrable _ _) hi ?_) (by positivity))
  intro u h
  dsimp only
  rw [triple_identity h.1 h.2, ← mul_div_assoc, ← div_mul_eq_mul_div]
  have hp : 0 ≤ 0.2983 + 0.00000471 * (u-145132) := by linarith [h.1]
  exact mul_le_mul (fraction_floor h.1 h.2) (mass_floor h.1 h.2)
    (by linarith [h.1]) (hp.trans (fraction_floor h.1 h.2))

/-- The integral main term exceeds the required 21158410 billionths. -/
theorem main_gain_lower : 21159899 / 10^9 ≤ mainGain := by
  unfold mainGain
  linarith [combined_gain, triple_gain_lower]

theorem main_table_entry : 21158410 ≤ 10^9 * mainGain := by
  linarith [main_gain_lower]

end SmoothQuadrature
