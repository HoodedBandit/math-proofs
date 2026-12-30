import AnalyticBounds.Cells

/-! The half-convolution of the small-prime harmonic density.
All arguments of this density are in ticks of 10⁻⁶. -/
namespace SmoothQuadrature
open Finset Real MeasureTheory intervalIntegral

noncomputable def left (v : ℝ) := max 12000 (v - 125700)
noncomputable def right (v : ℝ) := min 125700 (v - 12000)

noncomputable def sigma (v : ℝ) : ℝ :=
  ∫ r in left v..right v, 1 / (2*r*(v-r))

theorem endpoints {v : ℝ} (hv : 24000 ≤ v) (hu : v ≤ 148827) :
    0 < left v ∧ left v ≤ right v ∧ v - right v = left v ∧ v - left v = right v := by
  unfold left right
  rcases le_total v 137700 with h|h
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    constructor <;> [norm_num; exact ⟨by linarith,by ring,rfl⟩]
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    exact ⟨by linarith,by linarith,rfl,by ring⟩

theorem sigma_formula {v : ℝ} (hv : 24000 ≤ v) (hu : v ≤ 148827) :
    sigma v = harmonic (left v) (right v) / v := by
  obtain ⟨hl,hle,hr,hl'⟩ := endpoints hv hu
  have vp : 0 < v := by linarith
  have hp (r : ℝ) (hr' : r ∈ Set.uIcc (left v) (right v)) : 0 < r ∧ 0 < v-r := by
    rw [Set.uIcc_of_le hle] at hr'
    exact ⟨hl.trans_le hr'.1, by linarith [hr'.2]⟩
  have hi : IntervalIntegrable (fun r => 1 / (v-r)) volume (left v) (right v) := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun r h => (hp r h).2.ne')
  unfold sigma
  rw [integral_congr (g := fun r => (1/r + 1/(v-r))/(2*v)) ?_, intervalIntegral.integral_div,
    intervalIntegral.integral_add (harmonic_integrable hl hle) hi,
    integral_comp_sub_left (fun r : ℝ => 1/r) v, hr, hl']
  · unfold harmonic
    ring
  intro r h
  obtain ⟨h₁,h₂⟩ := hp r h
  field_simp
  ring

theorem harmonic_mono {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) : harmonic b c ≤ harmonic a d := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have hd := hc.trans_le hcd
  rw [harmonic_log hb hc, harmonic_log ha hd]
  exact log_le_log (by positivity) (div_le_div₀ hd.le hcd ha hab)

def lowerIndex (k : ℕ) := max 12000 (k - 125700)
def upperIndex (k : ℕ) := min 125700 (k - 12000)

theorem index_cast {k : ℕ} (hk : 24000 ≤ k) :
    (lowerIndex k : ℝ) = left k ∧ (upperIndex k : ℝ) = right k := by
  unfold lowerIndex upperIndex left right
  rw [Nat.cast_min, Nat.cast_max, Nat.cast_sub (show 12000 ≤ k by omega)]
  constructor
  · by_cases h : 125700 ≤ k
    · rw [Nat.cast_sub h]
      norm_num
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      norm_num
      omega
  · norm_num

def sigmaLow (S k : ℕ) := massLow S (lowerIndex (k+1)) (upperIndex k) / (k+1)
def sigmaHigh (S k : ℕ) := up (massHigh S (lowerIndex k) (upperIndex (k+1))) k

theorem sigma_point {k : ℕ} (hk : 24000 ≤ k) (hu : k < 148827) (S : ℕ)
    {v : ℝ} (hv : (k:ℝ) ≤ v) (hv' : v ≤ (k:ℝ)+1) :
    (sigmaLow S k : ℝ) ≤ S * sigma v ∧ S * sigma v ≤ (sigmaHigh S k : ℝ) := by
  have hp : 0 < k := by omega
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hv1 : 24000 ≤ v := le_trans (by exact_mod_cast hk) hv
  have hv2 : v ≤ 148827 := hv'.trans (by exact_mod_cast Nat.succ_le_of_lt hu)
  obtain ⟨hl,ha,_,_⟩ := endpoints hv1 hv2
  obtain ⟨ik,jk⟩ := index_cast hk
  obtain ⟨ik',jk'⟩ := index_cast (show 24000 ≤ k+1 by omega)
  rw [Nat.cast_add, Nat.cast_one] at ik' jk'
  have li : lowerIndex (k+1) ≤ upperIndex k := by unfold lowerIndex upperIndex; omega
  have ui : lowerIndex k ≤ upperIndex (k+1) := by unfold lowerIndex upperIndex; omega
  have inner := (grid_bounds (by unfold lowerIndex; omega) li S).1
  have outer := (grid_bounds (by unfold lowerIndex; omega) ui S).2
  rw [ik',jk] at inner
  rw [ik,jk'] at outer
  have hL : harmonic (left (k+1)) (right k) ≤ harmonic (left v) (right v) := by
    apply harmonic_mono hl
    · unfold left; gcongr
    · rw [← ik', ← jk]; exact_mod_cast li
    · unfold right; gcongr
  have hR : harmonic (left v) (right v) ≤ harmonic (left k) (right (k+1)) := by
    apply harmonic_mono _ _ ha
    · unfold right; gcongr
    · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 12000) (le_max_left _ _)
    · unfold left; gcongr
  rw [sigma_formula hv1 hv2, ← mul_div_assoc]
  constructor
  · refine (Nat.cast_div_le (m := massLow S _ _) (n := k+1)).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    have hm := inner.trans (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg S))
    exact div_le_div₀ ((Nat.cast_nonneg _).trans hm) hm hv0 hv'
  · refine le_trans ?_ (up_correct _ hp)
    exact div_le_div₀ (Nat.cast_nonneg _) ((mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg S)).trans outer)
      (by positivity) hv


theorem sigma_integrable {a b : ℝ} (ha : 24000 ≤ a) (hab : a ≤ b) (hb : b ≤ 148827) :
    IntervalIntegrable sigma volume a b := by
  have bounds (v : ℝ) (h : v ∈ Set.uIcc a b) : 24000 ≤ v ∧ v ≤ 148827 := by
    rw [Set.uIcc_of_le hab] at h
    exact ⟨ha.trans h.1, h.2.trans hb⟩
  have hp (v : ℝ) (h : v ∈ Set.uIcc a b) : 0 < left v ∧ 0 < right v := by
    obtain ⟨hl,hle,_,_⟩ := endpoints (bounds v h).1 (bounds v h).2
    exact ⟨hl,hl.trans_le hle⟩
  have cl : Continuous left := continuous_const.max (continuous_id.sub continuous_const)
  have cr : Continuous right := continuous_const.min (continuous_id.sub continuous_const)
  have cc : ContinuousOn (fun v => log (right v / left v) / v) (Set.uIcc a b) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · exact (cr.continuousOn.div cl.continuousOn (fun v h => (hp v h).1.ne')).log
        (fun v h => (div_pos (hp v h).2 (hp v h).1).ne')
    · intro v h
      exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 24000) (bounds v h).1)
  apply ContinuousOn.intervalIntegrable
  apply cc.congr
  intro v h
  rw [sigma_formula (bounds v h).1 (bounds v h).2, harmonic_log (hp v h).1 (hp v h).2]

/-- Integrating the pointwise certificate costs no additional rounding. -/
theorem sigma_cell {k : ℕ} (hk : 24000 ≤ k) (hu : k < 148827) (S : ℕ) :
    let I := ∫ v in (k:ℝ)..k+1, sigma v
    (sigmaLow S k : ℝ) ≤ S * I ∧ S * I ≤ (sigmaHigh S k : ℝ) := by
  have hle : (k:ℝ) ≤ k+1 := by linarith
  have hi := (sigma_integrable (by exact_mod_cast hk) hle
    (by exact_mod_cast Nat.succ_le_of_lt hu)).const_mul (S:ℝ)
  have hlo := integral_mono_on hle (_root_.intervalIntegrable_const (c := (sigmaLow S k : ℝ))) hi
    (fun v hv => (sigma_point hk hu S hv.1 hv.2).1)
  have hhi := integral_mono_on hle hi (_root_.intervalIntegrable_const (c := (sigmaHigh S k : ℝ)))
    (fun v hv => (sigma_point hk hu S hv.1 hv.2).2)
  simpa only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    add_sub_cancel_left, one_smul] using And.intro hlo hhi

theorem sigma_grid {m n : ℕ} (hm : 24000 ≤ m) (hmn : m ≤ n) (hn : n ≤ 148827) (S : ℕ) :
    let I := ∫ v in (m:ℝ)..n, sigma v
    (↑(∑ k ∈ Ico m n, sigmaLow S k) : ℝ) ≤ S * I ∧
    S * I ≤ (↑(∑ k ∈ Ico m n, sigmaHigh S k) : ℝ) := by
  have hi : ∀ k ∈ Set.Ico m n, IntervalIntegrable sigma volume (k:ℝ) (↑(k+1:ℕ)) := by
    intro k h
    exact sigma_integrable (by exact_mod_cast hm.trans h.1) (by exact_mod_cast Nat.le_succ k)
      (by exact_mod_cast (Nat.succ_le_of_lt h.2).trans hn)
  have h := sum_integral_adjacent_intervals_Ico (a := fun k => (k:ℝ)) hmn hi
  simp only [Nat.cast_add,Nat.cast_one] at h
  dsimp only
  rw [← h, Finset.mul_sum, Nat.cast_sum, Nat.cast_sum]
  constructor
  · exact sum_le_sum fun k hk => (sigma_cell (hm.trans (mem_Ico.mp hk).1)
      ((mem_Ico.mp hk).2.trans_le hn) S).1
  · exact sum_le_sum fun k hk => (sigma_cell (hm.trans (mem_Ico.mp hk).1)
      ((mem_Ico.mp hk).2.trans_le hn) S).2

end SmoothQuadrature
