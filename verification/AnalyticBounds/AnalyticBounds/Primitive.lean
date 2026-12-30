import AnalyticBounds.Harmonic

/-! Analytic alternative to summing 11895 rounded cells for the semiprime mass.
A cubic times a logarithm integrates exactly. Its relative error against
the true density is a fourth power throughout the entire range. -/
namespace SmoothQuadrature
open Real intervalIntegral MeasureTheory

noncomputable def term (n : ℕ) (c v : ℝ) :=
  (v-c)^(n+1) / ((n:ℝ)+1) * (log ((v-c)/c) - 1/((n:ℝ)+1))

theorem term_deriv (n : ℕ) {c v : ℝ} (hc : 0 < c) (hv : c < v) :
    HasDerivAt (term n c) ((v-c)^n * log ((v-c)/c)) v := by
  have hd : 0 < v-c := sub_pos.mpr hv
  have h := (hasDerivAt_id' v).sub_const c
  have hl := (h.div_const c).log (div_pos hd hc).ne'
  have ht := (((h.pow (n+1)).div_const ((n:ℝ)+1)).mul
    (hl.sub_const (1/((n:ℝ)+1))))
  convert ht using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  rw [pow_succ]
  field_simp
  ring

noncomputable def cubic (v : ℝ) : ℝ :=
  4/143000 - 6*v/143000^2 + 4*v^2/143000^3 - v^3/143000^4

noncomputable def antideriv (c v : ℝ) :=
  cubic c * term 0 c v +
  (-6/143000^2 + 8*c/143000^3 - 3*c^2/143000^4) * term 1 c v +
  (4/143000^3 - 3*c/143000^4) * term 2 c v -
  (1/143000^4) * term 3 c v

theorem antideriv_deriv {c v : ℝ} (hc : 0 < c) (hv : c < v) :
    HasDerivAt (antideriv c) (cubic v * log ((v-c)/c)) v := by
  have h0 := (term_deriv 0 hc hv).const_mul (cubic c)
  have h1 := (term_deriv 1 hc hv).const_mul (-6/143000^2 + 8*c/143000^3 - 3*c^2/143000^4)
  have h2 := (term_deriv 2 hc hv).const_mul (4/143000^3 - 3*c/143000^4)
  have h3 := (term_deriv 3 hc hv).const_mul (1/143000^4)
  convert (((h0.add h1).add h2).sub h3) using 1
  unfold cubic
  ring

theorem cubic_integral {a b c : ℝ} (hc : 0 < c) (ha : c < a) (hb : a ≤ b) :
    (∫ v in a..b, cubic v * log ((v-c)/c)) = antideriv c b - antideriv c a := by
  have hv (v : ℝ) (h : v ∈ Set.uIcc a b) : c < v := by
    rw [Set.uIcc_of_le hb] at h
    exact ha.trans_le h.1
  apply integral_eq_sub_of_hasDerivAt (fun v h => antideriv_deriv hc (hv v h))
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul
  · unfold cubic
    fun_prop
  · apply ContinuousOn.log
    · fun_prop
    · exact fun v h => (div_pos (sub_pos.mpr (hv v h)) hc).ne'

theorem cubic_bound {v : ℝ} (hv : 136932 ≤ v) (hv' : v ≤ 148827) :
    0.999996 ≤ cubic v * v ∧ cubic v * v ≤ 1 := by
  have h : |1 - v/143000| ≤ 0.043 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h 4
  rw [← abs_pow, abs_of_nonneg (by positivity)] at h4
  have he : cubic v * v = 1 - (1 - v/143000)^4 := by unfold cubic; ring
  rw [he]
  exact ⟨by linarith, sub_le_self _ (by positivity)⟩

end SmoothQuadrature
