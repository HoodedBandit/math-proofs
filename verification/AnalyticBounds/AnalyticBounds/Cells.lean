import AnalyticBounds.Harmonic

/-! Integer lower and upper certificates for the harmonic cells in §17.
The sum theorems apply at any precision and any pair of grid indices. -/

namespace SmoothQuadrature
open Finset Real MeasureTheory

def up (n d : ℕ) : ℕ := (n+d-1) / d

theorem up_correct (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (n : ℝ) / d ≤ (up n d : ℝ) := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
  have h := Nat.div_add_mod (n+d-1) d
  have h' := Nat.mod_lt (n+d-1) hd
  unfold up
  exact_mod_cast (show n ≤ (n+d-1)/d*d by rw [Nat.mul_comm]; omega)

def cellLow (S k : ℕ) := 2*S / (2*k+1)
def cellHigh (S k : ℕ) := up (S*(2*k+1)) (2*k*(k+1))

theorem cell {k : ℕ} (hk : 0 < k) (S : ℕ) :
    (cellLow S k : ℝ) ≤ S * harmonic k (k+1) ∧
    S * harmonic k (k+1) ≤ (cellHigh S k : ℝ) := by
  obtain ⟨lo,hi⟩ := harmonic_bounds (a := (k:ℝ)) (b := k+1) (by positivity) (by linarith)
  constructor
  · refine le_trans (Nat.cast_div_le (m := 2*S) (n := 2*k+1)) ?_
    push_cast
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg S))
    field_simp
    ring
  · refine le_trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg S)) ?_
    refine le_trans (le_of_eq ?_) (up_correct (S*(2*k+1)) (d := 2*k*(k+1)) (by positivity))
    push_cast
    rw [← mul_div_assoc]
    congr 1
    ring

theorem harmonic_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => 1 / u) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.div continuousOn_id
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  exact (ha.trans_le hx.1).ne'

theorem grid_sum {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, harmonic k (k+1) = harmonic m n := by
  have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun i => (i:ℝ)) (f := fun u => 1 / u) (μ := volume) hmn
    (fun k hk => harmonic_integrable (by dsimp; exact_mod_cast hm.trans_le hk.1)
      (by dsimp; exact_mod_cast Nat.le_succ k))
  simpa only [harmonic, Nat.cast_add, Nat.cast_one] using h

def massLow (S m n : ℕ) := ∑ k ∈ Ico m n, cellLow S k
def massHigh (S m n : ℕ) := ∑ k ∈ Ico m n, cellHigh S k

theorem grid_bounds {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (S : ℕ) :
    (massLow S m n : ℝ) ≤ S * harmonic m n ∧
    S * harmonic m n ≤ (massHigh S m n : ℝ) := by
  unfold massLow massHigh
  rw [← grid_sum hm hmn, Finset.mul_sum, Nat.cast_sum, Nat.cast_sum]
  exact ⟨sum_le_sum fun k hk => (cell (hm.trans_le (mem_Ico.mp hk).1) S).1,
    sum_le_sum fun k hk => (cell (hm.trans_le (mem_Ico.mp hk).1) S).2⟩

/-- A window of the small-prime measure, in the paper's exponent units. -/
theorem small_prime_window {m n : ℕ} (hm : 12000 ≤ m) (hmn : m ≤ n) (hn : n ≤ 125700) :
    let I := harmonic (m / (10^6 : ℝ)) (n / (10^6 : ℝ))
    (massLow (10^15) m n : ℝ) ≤ 10^15 * I ∧ I * 10^15 ≤ (massHigh (10^15) m n : ℝ) ∧
    (m : ℝ) / 10^6 ∈ Set.Icc (0.012 : ℝ) 0.1257 ∧
    (n : ℝ) / 10^6 ∈ Set.Icc (0.012 : ℝ) 0.1257 := by
  have hp : 0 < m := by omega
  have hn' := hp.trans_le hmn
  have h := grid_bounds hp hmn (10^15)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  dsimp only
  rw [rescale (by positivity) (by positivity) (by positivity), mul_comm (harmonic _ _)]
  refine ⟨h.1,h.2,?_,?_⟩
  all_goals
    have hl : (12000:ℝ) ≤ m := by exact_mod_cast hm
    have hu : (n:ℝ) ≤ 125700 := by exact_mod_cast hn
    have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
    constructor <;> linarith

end SmoothQuadrature
