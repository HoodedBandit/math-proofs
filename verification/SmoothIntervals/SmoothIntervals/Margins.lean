import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Affine margins from smooth-intervals §7 and Appendix B,
at the updated isolated-stars parameters. All exponents in millionths.
The conclusions bound the numerical expressions, not the exponential sums. -/
namespace Grimm.Margins
set_option maxHeartbeats 1000000

theorem constants :
    (3:ℝ)*399480 > 1000000 ∧ (11:ℝ)*399480 < 5000000 ∧
    (49603:ℝ)+2*148827+1 < 399480 ∧ (148827:ℝ)+1 < (9*399480-3000000)/4 ∧
    (5:ℝ)*125700+399479 > 1000000 ∧ (4:ℝ)*125700+399479+136932 > 1000000 ∧
    (148827:ℝ)-136932 < 12000 ∧ (136932:ℝ)-125700 < 12000 ∧
    (1000000:ℝ)-2*399479-49603-148827 = 2612 ∧
    (2:ℝ)*(148827-106000) < 136932 ∧ (3:ℝ)*(148827-106000) < 145132 := by
  norm_num

theorem cell {g r : ℝ} (hr : 106000 ≤ r) (hc : g+5*148827-3*r ≤ 449033) :
    g+5*148827-4*r < 399479 := by linarith

theorem limits {s b : ℝ} (hs : 0 ≤ s) (hw : s ≤ 49603)
    (hb : b = (2*399479-5*max s 30000)/3 - 20) :
    2*80000 < b ∧ 80000+s < b ∧ b < 399479 ∧ 399479+s < 3*b ∧
    148827 < b ∧ (s ≤ 30000 → 399479+s < 2*b) := by
  rcases max_choice s 30000 with h | h <;> rw [h] at hb <;>
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | linarith | (intro h'; linarith)

section
variable {s τ ρ y : ℝ}
local notation "f" => (1000000-τ+ρ)
local notation "m" => (τ-y)
local notation "d" => (y+ρ)

/-- A global bound on y from max(s,30000) ≥ s. -/
theorem upper (h : y ≤ (2*399479-5*max s 30000)/3 - 20 + 1/2) :
    3*y ≤ 2*399479-5*s-60+3/2 := by
  linarith only [h, le_max_left s (30000 : ℝ)]

theorem two_weight (hs : 0 ≤ s) (hw : s ≤ 49603)
    (ht : 399479+s-1/2 ≤ τ) (ht' : τ ≤ 399479+s+1/2)
    (hr' : ρ ≤ s+2)
    (hy : 80000-1/2 ≤ y) (hy' : y ≤ (2*399479-5*max s 30000)/3 - 20 + 1/2) :
    m > 0 ∧ 3*ρ < 2*y ∧ f-d > 300000 ∧
    (y ≤ 148817 → 3*y+ρ < f ∧
      -4*d+8*ρ ≤ -19/2 ∧ f-2*m-2*d+8*ρ ≤ -19/2 ∧
      2*f-4*m-2*d+8*ρ ≤ -19/2 ∧ -4*m-2*(f-d)+8*ρ ≤ -19/2) ∧
    (148817 ≤ y →
      f-2*m-2*d+8*ρ ≤ -4 ∧ ρ+3*y-2*m-2*d+8*ρ ≤ -4 ∧
      -2*d+8*ρ ≤ -4 ∧ ρ+3*y-f-2*d+8*ρ ≤ -4) := by
  have h := upper hy'
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · intro h₀
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  · intro h₁
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
end

section
variable {a v ρ : ℝ}
local notation "f" => (1000000-a-v+ρ)
local notation "r" => (ρ+f-v)

theorem free_factor (ha' : a ≤ 148828) (hv : v ≤ 460000)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ a+v-399480) :
    f > 390000 ∧ f-a > 240000 ∧ f > 2*a ∧ 2*r-3*f < -600000 ∧
    8*r-4*f-4*a ≤ -198448 ∧ 8*r-4*f+(f-2*r-2*a) ≤ -8 ∧
    8*r-4*f+(2*f-4*r-2*a) ≤ -99224 ∧ 8*r-4*f+(-4*r+2*(a-f)) ≤ -1905992 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end
end Grimm.Margins
