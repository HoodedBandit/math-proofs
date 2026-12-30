import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The elementary distribution range in §13. These bounds count
the actual multiples in a half-open interval, with arbitrary real endpoints.
No claim about the larger moduli of Lemmas 2 or 3 is used here. -/
namespace SmoothCounting
open Finset Filter Topology Real

noncomputable def block (x h : ℝ) : Finset ℕ := Ioc ⌊x⌋₊ ⌊x+h⌋₊
noncomputable def multiples (x h : ℝ) (d : ℕ) := (block x h).filter (d ∣ ·)
noncomputable def discrepancy (x h : ℝ) (d : ℕ) := ((multiples x h d).card : ℝ) - h/d

theorem in_block {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (n : ℕ) :
    n ∈ block x h ↔ x < n ∧ (n:ℝ) ≤ x+h := by
  rw [block, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (add_nonneg hx hh)]

theorem in_multiples {x h : ℝ} {d : ℕ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hd : 0 < d) (k : ℕ) :
    d*k ∈ multiples x h d ↔ k ∈ Ioc ⌊x/d⌋₊ ⌊(x+h)/d⌋₊ := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [multiples, mem_filter, in_block hx hh, mem_Ioc, Nat.floor_lt (by positivity),
    Nat.le_floor_iff (by positivity), div_lt_iff₀ hp, le_div_iff₀ hp, Nat.cast_mul, mul_comm (d:ℝ)]
  simp

theorem count_multiples {x h : ℝ} {d : ℕ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hd : 0 < d) :
    (multiples x h d).card = ⌊(x+h)/d⌋₊ - ⌊x/d⌋₊ := by
  rw [← Nat.card_Ioc]
  symm
  apply card_bij (fun k _ => d*k)
  · exact fun k hk => (in_multiples hx hh hd k).mpr hk
  · exact fun _ _ _ _ he => Nat.mul_left_cancel hd he
  · intro n hn
    obtain ⟨k,rfl⟩ := (mem_filter.mp hn).2
    exact ⟨k,(in_multiples hx hh hd k).mp hn,rfl⟩

theorem discrepancy_lt_one {x h : ℝ} {d : ℕ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hd : 0 < d) :
    |discrepancy x h d| < 1 := by
  have hle : x/d ≤ (x+h)/d := div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [discrepancy, count_multiples hx hh hd, Nat.cast_sub (Nat.floor_mono hle), abs_lt]
  have hlo := Nat.floor_le (show 0 ≤ x/d by positivity)
  have hhi := Nat.floor_le (show 0 ≤ (x+h)/d by positivity)
  have h₁ := Nat.lt_floor_add_one (x/d)
  have h₂ := Nat.lt_floor_add_one ((x+h)/d)
  have hsum : (x+h)/d = x/d+h/d := add_div _ _ _
  constructor <;> linarith

/-- Group all descriptions of a divisor into its coefficient first. -/
noncomputable def totalError (x h : ℝ) (Q : ℕ) (w : ℕ → ℝ) :=
  ∑ d ∈ Ioc 0 Q, w d * discrepancy x h d

theorem weighted_rounding {x h B : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h)
    (Q : ℕ) (w : ℕ → ℝ) (hw : ∀ d ∈ Ioc 0 Q, |w d| ≤ B) :
    |totalError x h Q w| ≤ Q * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hl := sum_le_card_nsmul (Ioc 0 Q) (fun d => |w d * discrepancy x h d|) B (by
    intro d hd
    dsimp only
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (discrepancy_lt_one hx hh (mem_Ioc.mp hd).1).le).trans
      (hw d hd))
  simpa only [Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] using hl

/-- A uniform power saving, including the small extra sieve factor.
The coefficient budget is half a tick in the exponent. -/
theorem small_moduli {x : ℝ} (hx : 1 ≤ x) {Q : ℕ} (hq : (Q:ℝ) ≤ x^(0.39947901:ℝ))
    (w : ℕ → ℝ) (hw : ∀ d ∈ Ioc 0 Q, |w d| ≤ x^(0.0000005:ℝ)) :
    |totalError x (x^(0.399480:ℝ)) Q w| / x^(0.399480:ℝ) ≤ x^(-(0.00000049:ℝ)) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  rw [div_le_iff₀ (by positivity : 0 < x^(0.399480:ℝ)), ← Real.rpow_add hp]
  refine (weighted_rounding hp.le (by positivity) Q w hw).trans ?_
  refine (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ x^(0.0000005:ℝ))).trans ?_
  rw [← Real.rpow_add hp]
  norm_num

theorem negligible_small_moduli (Q : ℝ → ℕ) (w : ℝ → ℕ → ℝ)
    (hq : ∀ᶠ x : ℝ in atTop, (Q x:ℝ) ≤ x^(0.39947901:ℝ))
    (hw : ∀ᶠ x : ℝ in atTop, ∀ d ∈ Ioc 0 (Q x), |w x d| ≤ x^(0.0000005:ℝ)) :
    Tendsto (fun x : ℝ => |totalError x (x^(0.399480:ℝ)) (Q x) (w x)| / x^(0.399480:ℝ))
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.00000049)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ), hq, hw] with x hx hq' hw'
    exact small_moduli hx hq' (w x) hw'

end SmoothCounting
