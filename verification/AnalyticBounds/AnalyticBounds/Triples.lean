import AnalyticBounds.Triangle

/-! On 145132 ≤ u ≤ 148827 a prime in a triple has exponent at most
u - 24000 ≤ 124827 < 125700. Thus no upper cutoff is lost below. -/
namespace SmoothQuadrature
open MeasureTheory intervalIntegral

noncomputable def prefixMass (u : ℝ) := ∫ v in (24000:ℝ)..u-12000, sigma v

/-- One third of the convolution of the semiprime density and dr/r. -/
noncomputable def tripleDensity (u : ℝ) :=
  (∫ v in (24000:ℝ)..u-12000, sigma v / (u-v)) / 3

theorem oriented {u : ℝ} (hu : 145132 ≤ u) (hu' : u ≤ 148827) :
    2 * prefixMass u = ∫ v in (24000:ℝ)..u-12000, v * sigma v / (u-v) := by
  have ht := swap_triangle (a:=12000) (b:=u-12000) (by norm_num) (by linarith)
  rw [show (2:ℝ)*12000 = 24000 by norm_num] at ht
  unfold prefixMass
  rw [← intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ (ht.trans ?_)
  · apply intervalIntegral.integral_congr
    intro v h
    rw [Set.uIcc_of_le (by linarith : (24000:ℝ) ≤ u-12000)] at h
    dsimp only
    unfold sigma left right
    rw [max_eq_left (by linarith [h.2]),min_eq_right (by linarith [h.2]),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro p _
    dsimp only
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · have hc := integral_comp_sub_left (fun p : ℝ => ∫ v in (p+12000)..(u-12000), 1/(p*(v-p))) u
        (a := 24000) (b := u-12000)
    rw [show u-(u-12000) = (12000:ℝ) by ring, show u-24000 = u-12000-12000 by ring] at hc
    rw [← hc]
    apply intervalIntegral.integral_congr
    intro v h
    rw [Set.uIcc_of_le (by linarith : (24000:ℝ) ≤ u-12000)] at h
    have hv : 0 < v := by linarith [h.1]
    have hv' : 0 < u-v := by linarith [h.2]
    dsimp only
    rw [sigma_formula h.1 (by linarith [h.2])]
    unfold left right
    rw [max_eq_left (by linarith [h.2]),min_eq_right (by linarith [h.2])]
    have he : (∫ x in ((u-v)+12000)..(u-12000), 1 / ((u-v)*(x-(u-v)))) =
        harmonic 12000 (v-12000) / (u-v) := by
      simp_rw [show ∀ x : ℝ, 1 / ((u-v)*(x-(u-v))) = (1/(x-(u-v)))/(u-v) from
        fun x => by simp only [div_eq_mul_inv, mul_inv]; ring]
      rw [intervalIntegral.integral_div, integral_comp_sub_right (fun x : ℝ => 1/x) (u-v),
        show u-v+12000-(u-v) = (12000:ℝ) by ring,
        show u-12000-(u-v) = v-12000 by ring]
      rfl
    rw [he]
    field_simp

theorem triple_identity {u : ℝ} (hu : 145132 ≤ u) (hu' : u ≤ 148827) :
    tripleDensity u = prefixMass u / u := by
  have h := sigma_integrable le_rfl (by linarith : (24000:ℝ) ≤ u-12000) (by linarith)
  have hd (v : ℝ) (hv : v ∈ Set.uIcc (24000:ℝ) (u-12000)) : 0 < u-v := by
    rw [Set.uIcc_of_le (by linarith : (24000:ℝ) ≤ u-12000)] at hv
    linarith [hv.2]
  have hh : IntervalIntegrable (fun v => v * sigma v / (u-v)) volume 24000 (u-12000) := by
    simp_rw [div_eq_mul_inv]
    exact (h.continuousOn_mul continuousOn_id).mul_continuousOn
      ((continuousOn_const.sub continuousOn_id).inv₀ (fun v hv => (hd v hv).ne'))
  have e : u * (∫ v in (24000:ℝ)..u-12000, sigma v / (u-v)) = prefixMass u + 2*prefixMass u := by
    rw [← intervalIntegral.integral_const_mul, oriented hu hu']
    unfold prefixMass
    rw [← intervalIntegral.integral_add h hh]
    apply intervalIntegral.integral_congr
    intro v hv
    have hp := hd v hv
    dsimp only
    field_simp
    ring
  unfold tripleDensity
  rw [div_eq_div_iff (by norm_num) (by linarith : u ≠ 0)]
  linarith

end SmoothQuadrature
